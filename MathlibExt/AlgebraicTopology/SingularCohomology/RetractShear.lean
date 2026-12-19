/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic
public import MathlibExt.AlgebraicTopology.SingularCohomology.Relative
public import MathlibExt.AlgebraicTopology.SingularCohomology.PairSequence
public import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! # Pullbacks in the singular cohomology splitting for a retract pair -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite HomologicalComplex
namespace AlgebraicTopology.RetractCohomology
universe u
variable (G : AddCommGrpCat.{u}) (P : TopPair.{u})

/- The left arrow in the actual relative-to-absolute sequence. -/
@[expose] def includeRel (n : ℕ) : (relativeSingularCohomologyFunctor G n).obj (op P) ⟶
    (singularCohomologyFunctor G n).obj (op P.fst) :=
  homologyMap ((singularCochainPairSequence G).obj (op P)).f n

private lemma map_htpy {X Y : TopCat.{u}} {f g : X ⟶ Y} (h : TopCat.Homotopy f g) (n : ℕ) :
    (singularCohomologyFunctor G n).map f.op = (singularCohomologyFunctor G n).map g.op := by
  let K := h.singularChainComplexFunctorObjMap (singularIntegralCoefficients : AddCommGrpCat.{u})
  exact ((forget₂ (ModuleCat ℤ) AddCommGrpCat.{u}).mapHomotopy
    (K.mapLinearHomCochainComplex ℤ G)).homologyMap_eq n

variable (r : P.fst ⟶ P.snd) (hr : TopCat.Homotopy (P.map ≫ r) (𝟙 P.snd))

include hr in
private lemma section_eq (n : ℕ) :
    (singularCohomologyFunctor G n).map r.op ≫
      (singularCohomologyFunctor G n).map P.map.op = 𝟙 _ := by
  let H := singularCohomologyFunctor G n
  change H.map r.op ≫ H.map P.map.op = _
  rw [← H.map_comp]; exact (map_htpy G hr n).trans (H.map_id _)

private def row (n : ℕ) : ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk (includeRel G P n) ((singularCohomologyFunctor G n).map P.map.op) (by
    let S := (singularCochainPairSequence G).obj (op P)
    change homologyMap S.f n ≫ homologyMap S.g n = 0
    rw [← homologyMap_comp, S.zero, homologyMap_zero])

include hr in
private lemma zero_delta (n : ℕ) :
    (singularCochainPairSequence_shortExact G (op P)).δ n (n + 1) rfl = 0 := by
  let R := row G P n
  have h : SplitEpi R.g := ⟨(singularCohomologyFunctor G n).map r.op, section_eq G P r hr n⟩
  have := h.epi
  let S := (singularCochainPairSequence G).obj (op P)
  have hz := (singularCochainPairSequence_shortExact G (op P)).comp_δ n (n + 1) rfl
  apply (cancel_epi R.g).mp
  exact hz.trans comp_zero.symm

private def splitting (n : ℕ) : (row G P n).Splitting := by
  let S := (singularCochainPairSequence G).obj (op P)
  let h := singularCochainPairSequence_shortExact G (op P)
  refine ShortComplex.Splitting.ofExactOfSection _ ?_ ((singularCohomologyFunctor G n).map r.op)
    (section_eq G P r hr n) ?_
  · exact h.homology_exact₂ n
  · change Mono (includeRel G P n)
    cases n with
    | zero =>
      exact (AddCommGrpCat.mono_iff_injective _).mpr (singularCohomologyPair_injective_zero G P)
    | succ n => exact (h.homology_exact₁ n (n + 1) rfl).mono_g_iff.mpr (zero_delta G P r hr n)

/-- **Cohomology of a retract pair splits by restriction and relative correction.**
Let $i:A\hookrightarrow X$ have a left inverse $r:X\to A$ up to homotopy. In every degree
$n\ge0$ and for any abelian coefficient group $G$, ordinary singular cohomology splits as
$H^n(X;G)\cong H^n(A;G)\oplus H^n(X,A;G)$. The first coordinate is restriction to $A$.
The relative coordinate maps back to $\alpha-r^*i^*\alpha$ in $H^n(X;G)$.

Source: The case of a strict retraction is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.1, Exercise 8(c), p. 205. The homotopy-left-inverse version and marked coordinates are
derived here from the cohomology sequence of the pair (§3.1, pp. 199–201). -/
def coordinates (n : ℕ) :
    (singularCohomologyFunctor G n).obj (op P.fst) ≅
      (singularCohomologyFunctor G n).obj (op P.snd) ⊞
        (relativeSingularCohomologyFunctor G n).obj (op P) :=
  (splitting G P r hr n).isoBinaryBiproduct ≪≫ biprod.braiding _ _

@[reassoc] lemma coordinates_inl_inv (n : ℕ) :
    biprod.inl ≫ (coordinates G P r hr n).inv = (singularCohomologyFunctor G n).map r.op := by
  dsimp only [coordinates, Iso.trans_inv, ShortComplex.Splitting.isoBinaryBiproduct_inv]
  rw [← biprod.braiding'_eq_braiding, ← Category.assoc]; erw [biprod.inl_desc, biprod.inr_desc]; rfl

@[reassoc] lemma coordinates_inr_inv (n : ℕ) :
    biprod.inr ≫ (coordinates G P r hr n).inv = includeRel G P n := by
  dsimp only [coordinates, Iso.trans_inv, ShortComplex.Splitting.isoBinaryBiproduct_inv]
  rw [← biprod.braiding'_eq_braiding, ← Category.assoc]; erw [biprod.inr_desc, biprod.inl_desc]; rfl

/- Projection onto relative cohomology along the extension of subspace classes by r. -/
def relativePart (n : ℕ) : (singularCohomologyFunctor G n).obj (op P.fst) ⟶
    (relativeSingularCohomologyFunctor G n).obj (op P) := (splitting G P r hr n).r

@[reassoc] lemma coordinates_fst (n : ℕ) :
    (coordinates G P r hr n).hom ≫ biprod.fst = (singularCohomologyFunctor G n).map P.map.op := by
  dsimp only [coordinates, Iso.trans_hom, ShortComplex.Splitting.isoBinaryBiproduct_hom]
  rw [Category.assoc]; erw [biprod.lift_fst, biprod.lift_snd]; rfl

@[reassoc] lemma coordinates_snd (n : ℕ) :
    (coordinates G P r hr n).hom ≫ biprod.snd = relativePart G P r hr n := by
  dsimp only [coordinates, Iso.trans_hom, ShortComplex.Splitting.isoBinaryBiproduct_hom]
  rw [Category.assoc]; erw [biprod.lift_snd, biprod.lift_fst]; rfl

@[reassoc] lemma correction (n : ℕ) : relativePart G P r hr n ≫ includeRel G P n =
    𝟙 _ - (singularCohomologyFunctor G n).map P.map.op ≫ (singularCohomologyFunctor G n).map r.op :=
  (splitting G P r hr n).r_f

@[reassoc] lemma include_part (n : ℕ) : includeRel G P n ≫ relativePart G P r hr n = 𝟙 _ :=
  (splitting G P r hr n).f_r

@[reassoc] lemma extend_part (n : ℕ) :
    (singularCohomologyFunctor G n).map r.op ≫ relativePart G P r hr n = 0 :=
  (splitting G P r hr n).s_r

variable (s : P.fst ⟶ P.snd) (hs : TopCat.Homotopy (P.map ≫ s) (𝟙 P.snd))

include hr hs in
/-- **The difference of two retraction pullbacks has a unique relative lift.**
Let $i:A\hookrightarrow X$ have homotopy left inverses $r,s:X\to A$. Fix an abelian group $G$
and a degree $n\ge0$ in singular cohomology. The difference $r^*-s^*:H^n(A;G)\to H^n(X;G)$
restricts to zero on $A$. If $j:H^n(X,A;G)\to H^n(X;G)$ is the relative-to-absolute map,
there is a unique homomorphism $D_{r,s}:H^n(A;G)\to H^n(X,A;G)$ with $jD_{r,s}=r^*-s^*$.
Thus the sign is the old extension minus the new extension.

Source: Derived here for the retract-pair problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.1, Exercise 8(c), p. 205. -/
theorem existsUnique_change (n : ℕ) : ∃! D : (singularCohomologyFunctor G n).obj (op P.snd) ⟶
    (relativeSingularCohomologyFunctor G n).obj (op P), D ≫ includeRel G P n =
    (singularCohomologyFunctor G n).map r.op - (singularCohomologyFunctor G n).map s.op := by
  have hi : Mono (includeRel G P n) := (splitting G P r hr n).mono_f
  let H := singularCohomologyFunctor G n
  have eq : (H.map r.op ≫ relativePart G P s hs n) ≫ includeRel G P n =
      H.map r.op - H.map s.op := by
    rw [Category.assoc, correction, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      section_eq G P r hr n, Category.id_comp]
  exact ⟨_, eq, fun d hd => (cancel_mono (includeRel G P n)).mp (hd.trans eq.symm)⟩

/-- **Changing a retraction changes only the relative coordinate, by a shear.**
Let $i:A\hookrightarrow X$ have homotopy left inverses $r,s:X\to A$. Fix an abelian group $G$
and a degree $n\ge0$ in singular cohomology. For $\alpha\in H^n(X;G)$, put $a=i^*\alpha$
in $H^n(A;G)$. Its old relative coordinate $b_r$ is the unique class in $H^n(X,A;G)$ with
$j b_r=\alpha-r^*a$, where $j:H^n(X,A;G)\to H^n(X;G)$ is the relative-to-absolute map.
Changing from $r$ to $s$ sends $(a,b_r)$ to $(a,b_r+D_{r,s}(a))$, where $D_{r,s}(a)$ is the
unique relative class with $jD_{r,s}(a)=r^*a-s^*a$.

Source: Derived here from the splitting posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.1, Exercise 8(c), p. 205. -/
theorem change_retraction (n : ℕ) : relativePart G P s hs n = relativePart G P r hr n +
    (singularCohomologyFunctor G n).map P.map.op ≫ (singularCohomologyFunctor G n).map r.op ≫
      relativePart G P s hs n := by
  let H := singularCohomologyFunctor G n
  have id : relativePart G P r hr n ≫ includeRel G P n + H.map P.map.op ≫ H.map r.op = 𝟙 _ :=
    (splitting G P r hr n).id
  have e := congrArg (· ≫ relativePart G P s hs n) id
  simpa only [Preadditive.add_comp, Category.assoc, include_part, Category.comp_id,
    Category.id_comp] using e.symm

variable {Q : TopPair.{u}} (f : P ⟶ Q)

@[reassoc] lemma include_naturality (n : ℕ) :
    (relativeSingularCohomologyFunctor G n).map f.op ≫ includeRel G P n =
      includeRel G Q n ≫ (singularCohomologyFunctor G n).map (TopPair.Hom.fst f).op := by
  let k := (singularCochainPairSequence G).map f.op
  let S := singularCochainPairSequence G
  change homologyMap k.τ₁ n ≫ homologyMap (S.obj (op P)).f n =
    homologyMap (S.obj (op Q)).f n ≫ homologyMap k.τ₂ n
  rw [← homologyMap_comp, ← homologyMap_comp, k.comm₁₂]

variable (t : Q.fst ⟶ Q.snd) (ht : TopCat.Homotopy (Q.map ≫ t) (𝟙 Q.snd))

/-- **Pullback between retract pairs has a relative off-diagonal term.**
Let $F:(X,A)\to(Y,B)$ be a continuous map of pairs. Choose homotopy left inverses
$r:X\to A$ and $t:Y\to B$ of the inclusions. Fix an abelian group $G$ and a degree $n\ge0$
in singular cohomology. Write a class in $H^n(Y;G)$ in the coordinates for $t$ as $(a,b)$,
with $a\in H^n(B;G)$ and $b\in H^n(Y,B;G)$. Its pullback in $H^n(X;G)$ has coordinates
$((F|_A)^*a,F_{\rm rel}^*b+p_r(F^*t^*a))$ for $r$, where $F_{\rm rel}^*$ is the pullback
from $H^n(Y,B;G)$ to $H^n(X,A;G)$. For $x\in H^n(X;G)$, $p_r(x)$ is the unique relative
class with $j p_r(x)=x-r^*(x|_A)$ under the relative-to-absolute map $j:H^n(X,A;G)\to H^n(X;G)$.
The retractions need not commute with $F$.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.1, Exercise 8(c), p. 205, using naturality for maps of pairs on p. 201. -/
theorem pullback_coordinates (n : ℕ) :
    let H := singularCohomologyFunctor G n
    let F := H.map (TopPair.Hom.fst f).op
    F ≫ H.map P.map.op = H.map Q.map.op ≫ H.map (TopPair.Hom.snd f).op ∧
      F ≫ relativePart G P r hr n = relativePart G Q t ht n ≫
        (relativeSingularCohomologyFunctor G n).map f.op + H.map Q.map.op ≫ H.map t.op ≫
        F ≫ relativePart G P r hr n := by
  intro H F; constructor
  · change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
    rw [← H.map_comp, ← H.map_comp]; exact congrArg H.map (congrArg Quiver.Hom.op f.hom.w.symm)
  · have id : relativePart G Q t ht n ≫ includeRel G Q n + H.map Q.map.op ≫ H.map t.op = 𝟙 _ :=
      (splitting G Q t ht n).id
    have e := congrArg (· ≫ F ≫ relativePart G P r hr n) id
    simp only [Category.id_comp, Preadditive.add_comp, Category.assoc] at e
    rw [← include_naturality_assoc G P f n, include_part, Category.comp_id] at e
    exact e.symm

lemma offDiagonal_zero_of_compatible
    (h : TopCat.Homotopy (TopPair.Hom.fst f ≫ t) (r ≫ TopPair.Hom.snd f)) (n : ℕ) :
    let H := singularCohomologyFunctor G n
    H.map t.op ≫ H.map (TopPair.Hom.fst f).op ≫ relativePart G P r hr n = 0 := by
  intro H
  have e : H.map t.op ≫ H.map (TopPair.Hom.fst f).op = H.map (TopPair.Hom.snd f).op ≫ H.map r.op :=
    (H.map_comp t.op (TopPair.Hom.fst f).op).symm.trans
      ((map_htpy G h n).trans (H.map_comp (TopPair.Hom.snd f).op r.op))
  rw [← Category.assoc, e, Category.assoc, extend_part, comp_zero]

end AlgebraicTopology.RetractCohomology
