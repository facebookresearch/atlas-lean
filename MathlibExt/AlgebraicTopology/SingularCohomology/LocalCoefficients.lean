/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import MathlibExt.Analysis.Convex.StdSimplexHull

/-!
# Singular cochains with local coefficients

A cochain chooses a parallel lift on each singular simplex. Restriction of a lift along a simplex
map is invertible, so a coface extends the lift on a face to its containing simplex. In coordinates
at the first vertex this reverses the direction of transport used for chains.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.H,
  pp. 330–331 (lifts and value at a vertex) and p. 333 (cochains). Page numbers here are those
  of that edition.
-/

public noncomputable section

open CategoryTheory Convexity AlgebraicTopology Function
open scoped Simplicial

namespace LocalCoefficientSystem.SingularCochains

universe u v

variable {X : Type u} [TopologicalSpace X] (L : LocalCoefficientSystem.{u, v} X)

abbrev Simplex (n : SimplexCategory) := StdSimplex ℝ (Fin (n.len + 1))
abbrev first (n : SimplexCategory) : Simplex n := StdSimplex.single 0

private instance instSimplyConnectedSimplex (n : SimplexCategory) :
    SimplyConnectedSpace (Simplex n) := by
  let ι := Fin (n.len + 1)
  have : ContractibleSpace (Set.range (fun t : StdSimplex ℝ ι => ⇑t.weights)) :=
    MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights.contractibleSpace
      (Set.range_nonempty _)
  have := (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).toHomeomorph.contractibleSpace
  infer_instance

abbrev parallel (F : LocalCoefficientSystem.{u, v} X) :
    AddSubgroup ((b : FundamentalGroupoid X) → F.obj b) :=
  AddGrpCat.sectionsAddSubgroup (F ⋙ forget₂ AddCommGrpCat AddGrpCat)

abbrev Lift {A : Type*} [TopologicalSpace A] (s : C(A, X)) :=
  parallel (FundamentalGroupoid.map s ⋙ L)

private def ev {A : Type*} [TopologicalSpace A] (s : C(A, X)) (a : A) :
    Lift L s →+ L.obj ⟨s a⟩ where
  toFun t := t.val ⟨a⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private def atPoint {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] (s : C(A, X))
    (a : A) : Lift L s ≃+ L.obj ⟨s a⟩ := by
  let F := FundamentalGroupoid.map s ⋙ L
  let p (b : FundamentalGroupoid A) : FundamentalGroupoid.mk a ⟶ b :=
    ⟦PathConnectedSpace.somePath a b.as⟧
  refine AddEquiv.ofBijective (ev L s a) ⟨fun t t' h => ?_, fun r => ?_⟩
  · exact Subtype.ext (funext fun b => (t.property (p b)).symm.trans
      ((congrArg (F.map (p b)) h).trans (t'.property (p b))))
  · refine ⟨⟨fun b => F.map (p b) r, fun {b c} f => ?_⟩, ?_⟩
    · exact (ConcreteCategory.congr_hom (F.map_comp (p b) f) r).symm.trans
        (congrArg (fun q => F.map (X := ⟨a⟩) (Y := c) q r)
          (Subsingleton.elim (α := Path.Homotopic.Quotient a c.as) _ _))
    · change F.map (p ⟨a⟩) r = r
      rw [show p ⟨a⟩ = 𝟙 _ from Subsingleton.elim (α := Path.Homotopic.Quotient a a) _ _, F.map_id]
      rfl

private def restrict {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (s : C(B, X)) (f : C(A, B)) : Lift L s →+ Lift L (s.comp f) where
  toFun t := ⟨fun a => t.val ⟨f a.as⟩, fun {a b} p => by
    have h := t.property ((FundamentalGroupoid.map f).map p)
    change L.map (p.map (s.comp f)) _ = _
    rw [Path.Homotopic.Quotient.map_comp]; exact h⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private def restrictEquiv {n m : SimplexCategory} (s : C(Simplex m, X))
    (f : C(Simplex n, Simplex m)) : Lift L s ≃+ Lift L (s.comp f) := by
  let a := first n
  have eq : ev L (s.comp f) a ∘ restrict L s f = ev L s (f a) := rfl
  exact AddEquiv.ofBijective _ (((atPoint L (s.comp f) a).bijective.of_comp_iff' _).mp
    (eq ▸ (atPoint L s (f a)).bijective))

abbrev Cochains (n : SimplexCategory) := (s : C(Simplex n, X)) → Lift L s

/-- **First-vertex coordinates for singular cochains with local coefficients.**
For a local system $L$ of abelian groups on a space $X$, the group of singular cochains in
degree $n$ is identified, by evaluation at the first vertex, with the product of the fibres
$L_{\sigma(v_0)}$ indexed by all singular $n$-simplices $\sigma$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.H, pp. 331 and 333, for determination of a simplex lift by a single value and
for cochains assigning lifts. The product description for a functor on paths is derived here. -/
def coordinates (n : ℕ) : Cochains L ⦋n⦌ ≃+ ((s : C(Simplex ⦋n⦌, X)) → L.obj ⟨s (first _)⟩) :=
  AddEquiv.piCongrRight fun s => atPoint L s (first _)

lemma coordinates_apply (n : ℕ) (c : Cochains L ⦋n⦌) (s : C(Simplex ⦋n⦌, X)) :
    coordinates L n c s = (c s).val ⟨first _⟩ := by rfl

private def extend {n m : SimplexCategory} (f : C(Simplex n, Simplex m)) :
    Cochains L n →+ Cochains L m where
  toFun c s := (restrictEquiv L s f).symm (c (s.comp f))
  map_zero' := funext fun s => map_zero (restrictEquiv L s f).symm
  map_add' _ _ := funext fun s => map_add (restrictEquiv L s f).symm _ _

private lemma extend_on {n m : SimplexCategory} (f : C(Simplex n, Simplex m)) (c : Cochains L n)
    (s : C(Simplex m, X)) (a : Simplex n) :
    (extend L f c s).val ⟨f a⟩ = (c (s.comp f)).val ⟨a⟩ :=
  congrArg (fun t : Lift L (s.comp f) => t.val ⟨a⟩)
    ((restrictEquiv L s f).apply_symm_apply (c (s.comp f)))

private lemma extend_id (n : SimplexCategory) :
    extend L (ContinuousMap.id (Simplex n)) = .id _ := by
  ext c s : 2
  apply (atPoint L s (first n)).injective
  exact extend_on L _ c s (first n)

private lemma extend_comp {n m k : SimplexCategory} (f : C(Simplex n, Simplex m))
    (g : C(Simplex m, Simplex k)) :
    extend L (g.comp f) = (extend L g).comp (extend L f) := by
  apply AddMonoidHom.ext; intro c; funext s
  apply (atPoint L s (g (f (first n)))).injective
  exact (extend_on L (g.comp f) c s (first n)).trans ((extend_on L f c (s.comp g) _).symm.trans
    (extend_on L g (extend L f c) s _).symm)

def cochainMap {n m : SimplexCategory} (f : n ⟶ m) : Cochains L n →+ Cochains L m :=
  extend L (SimplexCategory.toTop₀.map f).hom

@[expose] def cosimplicial : CosimplicialObject AddCommGrpCat.{max u v} where
  obj n := AddCommGrpCat.of (Cochains L n)
  map f := AddCommGrpCat.ofHom (cochainMap L f)
  map_id n := by
    unfold cochainMap; rw [SimplexCategory.toTop₀.map_id]
    exact congrArg AddCommGrpCat.ofHom (extend_id L n)
  map_comp f g := by
    unfold cochainMap; rw [SimplexCategory.toTop₀.map_comp]
    exact congrArg AddCommGrpCat.ofHom (extend_comp L _ _)

abbrev complex := (alternatingCofaceMapComplex _).obj (cosimplicial L)

/-- **Singular cohomology with local coefficients.**
For a space $X$ and a local system $L$ of abelian groups, $H^n(X;L)$ is the degree-$n$
cohomology of singular cochains with values in $L$. A cochain assigns a parallel lift to each
simplex. Its coboundary is the alternating sum of the extensions of the lifts on the faces.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.H, p. 333, for cochains with coefficients in a bundle of abelian groups.
The formulation for a functor on the fundamental groupoid is used here. -/
def cohomology (n : ℕ) : AddCommGrpCat.{max u v} := (complex L).homology n

abbrev face {n : ℕ} (i : Fin (n + 2)) : C(Simplex ⦋n⦌, Simplex ⦋n + 1⦌) :=
  (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom

lemma face_first {n : ℕ} (i : Fin (n + 2)) : face i (first _) = StdSimplex.single (i.succAbove 0) :=
  StdSimplex.map_single _ _

/-- **Coboundary of a singular cochain with local coefficients.**
For a local system of abelian groups, the coboundary from degree $n$ to $n + 1$ is the sum of the
cofaces with coefficients $(-1)^i$, where $i$ is the omitted vertex. Each coface extends the
coefficient lift from that face to the whole simplex.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.H, p. 333, for the usual coboundary on cochains assigning lifts. -/
theorem differential (n : ℕ) : (complex L).d n (n + 1) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (cosimplicial L).δ i := by
  change (AlternatingCofaceMapComplex.obj (cosimplicial L)).d n (n + 1) = _
  simp [AlternatingCofaceMapComplex.obj, CochainComplex.of_d, AlternatingCofaceMapComplex.objD]

/-- **Transport from a face to the first vertex.**
Let $c$ be a cochain, $\sigma$ a singular simplex and $d_i$ its $i$-th face inclusion. At the
first vertex of $\sigma$, the $i$-th coface of $c$ has the value of $c(\sigma d_i)$ at its
first vertex, transported along the image of any path from $d_i(v_0)$ to $v_0$. When $i=0$
this goes from $v_1$ back to $v_0$; for $i>0$ one may use the constant path at $v_0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.H, pp. 331 and 333, for evaluation of a simplex lift at a vertex and the
coboundary on lifts. The explicit backward-transport formula is derived here. -/
theorem coface_at_first {n : ℕ} (i : Fin (n + 2)) (c : Cochains L ⦋n⦌)
    (s : C(Simplex ⦋n + 1⦌, X)) (p : Path (face i (first _)) (first _)) :
    ((cosimplicial L).δ i c s).val ⟨first _⟩ =
      L.map (X := ⟨_⟩) (Y := ⟨_⟩) (Path.Homotopic.Quotient.mk (p.map s.continuous))
        ((c (s.comp (face i))).val ⟨first _⟩) := by
  rw [← extend_on L (face i) c s (first _)]
  exact ((extend L (face i) c s).property (Path.Homotopic.Quotient.mk p)).symm

lemma first_omitted {n : ℕ} : face (0 : Fin (n + 2)) (first _) = StdSimplex.single 1 :=
  face_first 0

lemma first_retained {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ 0) : face i (first _) = first _ := by
  rw [face_first, Fin.succAbove_ne_zero_zero hi]

/-- **The alternating coboundary in first-vertex coordinates.**
For a singular $(n+1)$-simplex $\sigma$, the value of the coboundary of $c$ is the sum over
faces $i$ of $(-1)^i$ times the first-vertex value of $c(\sigma d_i)$ transported back to
$\sigma(v_0)$. Any path in the simplex from $d_i(v_0)$ to $v_0$ gives the same term. Only the
zeroth face changes the vertex, from $v_1$ to $v_0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.H, pp. 331 and 333, for the first-vertex convention for lifts and the usual
coboundary on cochains assigning lifts. The coordinate formula is derived here. -/
theorem coboundary_at_first {n : ℕ} (c : Cochains L ⦋n⦌) (s : C(Simplex ⦋n + 1⦌, X))
    (p : (i : Fin (n + 2)) → Path (face i (first _)) (first _)) :
    coordinates L (n + 1) ((complex L).d n (n + 1) c) s =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        L.map (X := ⟨_⟩) (Y := ⟨_⟩) (Path.Homotopic.Quotient.mk ((p i).map s.continuous))
          (coordinates L n c (s.comp (face i))) := by
  let E : ((cosimplicial L).obj ⦋n⦌ ⟶ (cosimplicial L).obj ⦋n + 1⦌) →+ L.obj ⟨s (first _)⟩ :=
    let es := Pi.evalAddMonoidHom (fun σ : C(Simplex ⦋n + 1⦌, X) => ↥(Lift L σ)) s
    (ev L s (first _)).comp
      (es.comp ((AddMonoidHom.eval c).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom))
  change E ((complex L).d n (n + 1)) = _
  rw [differential, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [map_zsmul]; exact congrArg (_ • ·) (coface_at_first L i c s (p i))

private lemma closed_iff (c : Cochains L ⦋0⦌) : (complex L).d 0 1 c = 0 ↔
    extend L (face 0) c = extend L (face 1) c := by
  rw [differential, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul]
  exact add_neg_eq_zero

private def atConstant (c : Cochains L ⦋0⦌) (x : X) : L.obj ⟨x⟩ :=
  (c (ContinuousMap.const _ x)).val ⟨first _⟩

private lemma zero_value (c : Cochains L ⦋0⦌) (s : C(Simplex ⦋0⦌, X)) (a : Simplex ⦋0⦌) :
    (c s).val ⟨a⟩ = atConstant L c (s a) := by
  obtain ⟨x, rfl⟩ : ∃ x : X, ContinuousMap.const _ x = s :=
    ⟨s a, ContinuousMap.ext (fun b => congrArg s (Subsingleton.elim a b))⟩
  rw [Subsingleton.elim a (first ⦋0⦌)]; rfl

private lemma edge_lift (c : Cochains L ⦋0⦌) (hc : (complex L).d 0 1 c = 0)
    (p : C(unitInterval, X)) :
    ∃ t : Lift L p, t.val ⟨0⟩ = atConstant L c (p 0) ∧ t.val ⟨1⟩ = atConstant L c (p 1) := by
  let e := StdSimplex.homeomorphI
  let s := p.comp ⟨e, e.continuous⟩
  let b : C(unitInterval, Simplex ⦋1⦌) := ⟨e.symm, e.symm.continuous⟩
  let t := extend L (face 1) c s
  have ht (i : Fin 2) : t = extend L (face i) c s := by
    fin_cases i
    · exact congrFun ((closed_iff L c).mp hc).symm s
    · rfl
  have h (i : Fin 2) : t.val ⟨face i (first _)⟩ = atConstant L c (s (face i (first _))) := by
    rw [ht i, extend_on, zero_value]
    rfl
  have hk (z : unitInterval) (i : Fin 2) (hz : b z = face i (first _)) :
      (restrict L s b t).val ⟨z⟩ = atConstant L c ((s.comp b) z) := by
    change t.val ⟨b z⟩ = atConstant L c (s (b z)); rw [hz]; exact h i
  have eq : s.comp b = p := ContinuousMap.ext (fun z => congrArg p (e.apply_symm_apply z))
  rw [← eq]
  refine ⟨restrict L s b t, hk 0 1 ?_, hk 1 0 ?_⟩
  · rw [face_first]; exact StdSimplex.homeomorphI_symm_zero
  · rw [face_first]; exact StdSimplex.homeomorphI_symm_one

private def ofClosed (c : Cochains L ⦋0⦌) (hc : (complex L).d 0 1 c = 0) : parallel L := by
  refine ⟨fun x => atConstant L c x.as, fun {a b} f => ?_⟩
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  change L.map (X := ⟨a⟩) (Y := ⟨b⟩) f (atConstant L c a) = atConstant L c b
  obtain ⟨p⟩ := f
  obtain ⟨p, ha, hb⟩ := p
  change p 0 = a at ha; change p 1 = b at hb; subst a; subst b
  obtain ⟨t, h0, h1⟩ := edge_lift L c hc p
  let q : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  exact ((congrArg (L.map (X := ⟨p 0⟩) (Y := ⟨p 1⟩) ((Path.Homotopic.Quotient.mk q).map p))
    h0.symm).trans (t.property (Path.Homotopic.Quotient.mk q))).trans h1

private def fromGlobal (t : parallel L) (n : SimplexCategory) : Cochains L n := fun s =>
  ⟨fun z => t.val ⟨s z.as⟩, fun {_ _} f => t.property ((FundamentalGroupoid.map s).map f)⟩

private lemma extend_global {n m : SimplexCategory} (f : C(Simplex n, Simplex m)) (t : parallel L) :
    extend L f (fromGlobal L t n) = fromGlobal L t m := by
  funext s; apply (atPoint L s (f (first n))).injective
  exact extend_on L f _ s (first n)

private def fromGlobalKer : parallel L →+ ((complex L).d 0 1).hom.ker where
  toFun t := ⟨fromGlobal L t ⦋0⦌, (closed_iff L _).mpr (by rw [extend_global, extend_global])⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma fromGlobal_bijective : Bijective (fromGlobalKer L) := by
  constructor
  · intro a b h
    exact Subtype.ext (funext fun x =>
      congrArg (fun z : ((complex L).d 0 1).hom.ker => atConstant L z.val x.as) h)
  · rintro ⟨c, hc⟩
    refine ⟨ofClosed L c hc, Subtype.ext ?_⟩
    funext s; apply Subtype.ext; funext a
    exact (zero_value L c s a.as).symm

/-- **Zeroth singular cohomology with local coefficients.**
For a local system $L$ of abelian groups on any space $X$, $H^0(X;L)$ is isomorphic to the group
of families $a_x\in L_x$ preserved by transport along every path. No connectedness is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.H, p. 333, for cochains assigning local lifts and their coboundary. The
identification with parallel sections in degree zero is derived here. -/
def zeroIso : cohomology L 0 ≅ AddCommGrpCat.of (parallel L) := by
  refine (complex L).isoHomologyπ₀.symm ≪≫
    (complex L).cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫ ((complex L).sc' 0 0 1).abCyclesIso ≪≫ ?_
  change AddCommGrpCat.of ((complex L).d 0 1).hom.ker ≅ _
  exact (AddEquiv.ofBijective (fromGlobalKer L) (fromGlobal_bijective L)).symm.toAddCommGrpIso

end LocalCoefficientSystem.SingularCochains
