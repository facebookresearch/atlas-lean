/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
import MathlibExt.AlgebraicTopology.SimplicialSet.ChainComplexColimits
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Excision and the signed exact sequence for simplicial unions

Simplicial chains preserve pushouts. Passing to the two relative cokernels gives an actual
chain isomorphism, not just an isomorphism on homology. For two subcomplexes the chains
of the union give the third term of the signed short exact sequence without subdivision.

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Corollary 2.24, p. 126; §2.2, pp. 149–150. Page numbers refer to that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial

universe u v w

namespace SSetPair

variable {C : Type w} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C]
variable {P Q : SSetPair.{u}} (f : P ⟶ Q) (R : C)

private abbrev K (X : SSet.{u}) := X.chainComplex R
private abbrev Cmap {X Y : SSet.{u}} (g : X ⟶ Y) := SSet.chainComplexMap g R
private abbrev relπ (A : SSetPair.{u}) : K R A.right ⟶ A.chainComplex R := A.chainComplexπ R
private lemma relπ_naturality : relπ R P ≫ chainComplexMap f R = Cmap R f.hom.right ≫ relπ R Q :=
  (((chainComplexFunctorπ C).app R).naturality f).symm

/-- **Excision on relative simplicial chains for a pushout of pairs.** Let a morphism of
simplicial pairs $(B,I)\to(X,A)$ exhibit $X$ as the pushout of $B\leftarrow I\to A$.
For a coefficient object in a preadditive category admitting the required coproducts, the
induced map of unnormalized relative chain complexes is an isomorphism. The attaching map
$I\to A$ need not be injective.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Corollary 2.24, p. 126, for integral relative homology of a union of CW
subcomplexes. The pushout statement on simplicial chains with coefficient objects is derived
here. -/
theorem isIso_chainComplexMap_of_isPushout (h : IsPushout P.hom f.hom.left f.hom.right Q.hom) :
    IsIso (chainComplexMap f R) := by
  let F := (SSet.chainComplexFunctor C).obj R
  let t := F.map P.hom
  let b := F.map Q.hom
  let ht := P.isColimitCokernelCoforkChainComplex R
  let hb := Q.isColimitCokernelCoforkChainComplex R
  let _ : HasCokernel t := ⟨⟨_, ht⟩⟩
  let _ : HasCokernel b := ⟨⟨_, hb⟩⟩
  let e := ht.coconePointUniqueUpToIso (cokernelIsCokernel t)
  let d := hb.coconePointUniqueUpToIso (cokernelIsCokernel b)
  have he : relπ R P ≫ e.hom = cokernel.π t :=
    ht.comp_coconePointUniqueUpToIso_hom _ WalkingParallelPair.one
  have hd : relπ R Q ≫ d.hom = cokernel.π b :=
    hb.comp_coconePointUniqueUpToIso_hom _ WalkingParallelPair.one
  have hs := F.map_isPushout h
  let c := cokernel.map t b (F.map f.hom.left) (F.map f.hom.right) hs.w
  have : IsIso c := isIso_cokernel_map_of_isPushout hs
  apply IsIso.of_isIso_fac_right (f := d.hom) (h := e.hom ≫ c)
  have : Epi (relπ R P) := inferInstanceAs (Epi (P.chainComplexπ R))
  apply (cancel_epi (relπ R P)).mp
  erw [← Category.assoc, relπ_naturality, Category.assoc, hd, ← Category.assoc, he]
  exact (cokernel.π_desc ..).symm

end SSetPair

namespace SSet.Subcomplex

variable {X : SSet.{u}} (A B : X.Subcomplex)

private abbrev inter := (A ⊓ B : X.Subcomplex).toSSet
private abbrev union := (A ⊔ B : X.Subcomplex).toSSet
private abbrev iA : inter A B ⟶ A.toSSet := homOfLE inf_le_left
private abbrev iB : inter A B ⟶ B.toSSet := homOfLE inf_le_right
private abbrev jA : A.toSSet ⟶ union A B := homOfLE le_sup_left
private abbrev jB : B.toSSet ⟶ union A B := homOfLE le_sup_right
private lemma square : IsPushout (iA A B) (iB A B) (jA A B) (jB A B) :=
  BicartSq.isPushout (show BicartSq (A ⊓ B) A B (A ⊔ B) from ⟨rfl, rfl⟩)

-- The pair map for excising the first piece. The source's ambient simplicial set is B.
abbrev excisionInclusion : SSetPair.of (homOfLE (inf_le_right : A ⊓ B ≤ B)) ⟶
    SSetPair.of (homOfLE (le_sup_left : A ≤ A ⊔ B)) :=
  SSetPair.homMk (homOfLE inf_le_left) (homOfLE le_sup_right) rfl

variable {C : Type w} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- **Excision for the union of two simplicial subcomplexes.** For subcomplexes $A,B$ of
a simplicial set, the inclusion $(B,A\cap B)\to(A\cup B,A)$ induces an isomorphism on
relative simplicial homology in every degree. Coefficients are an object of a preadditive
category with homology and the required coproducts. The intersection may be empty.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Corollary 2.24, p. 126, for integral singular homology of CW pairs.
The simplicial-set version with coefficient objects is derived here. -/
theorem isIso_excisionInclusion_homologyMap [CategoryWithHomology C] (n : ℕ) :
    IsIso (SSetPair.homologyMap (excisionInclusion A B) R n) := by
  have := SSetPair.isIso_chainComplexMap_of_isPushout (excisionInclusion A B) R (square A B).flip
  exact (HomologicalComplex.homologyFunctor C _ n).map_isIso _

-- The same inclusion, bundled with its inverse for the relative boundary comparison.
abbrev unionExcisionIso [CategoryWithHomology C] (n : ℕ) :=
  @asIso _ _ _ _ _ (isIso_excisionInclusion_homologyMap A B R n)

end SSet.Subcomplex

namespace SSet.Subcomplex

variable {X : SSet.{u}} (A B : X.Subcomplex)
variable {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (R : C)

private abbrev chains := (SSet.chainComplexFunctor C).obj R
private abbrev mI := SSet.chainComplexMap (iA A B) R
private abbrev mJ := SSet.chainComplexMap (iB A B) R
private abbrev mL := SSet.chainComplexMap (jA A B) R
private abbrev mR := SSet.chainComplexMap (jB A B) R
private lemma chainSquare : IsPushout (mI A B R) (mJ A B R) (mL A B R) (mR A B R) :=
  (chains R).map_isPushout (square A B)
private abbrev seq := (chainSquare A B R).shortComplex
private lemma ses : (seq A B R).ShortExact where
  exact := (chainSquare A B R).exact_shortComplex
  epi_g := (chainSquare A B R).epi_shortComplex_g
  mono_f := by
    have hm : Mono (mI A B R) :=
      inferInstanceAs (Mono (SSet.chainComplexMap (SSetPair.of (iA A B)).hom R))
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ (mI A B R) (-(mJ A B R)) hm

/-- **The signed Mayer–Vietoris boundary for two simplicial subcomplexes.** For subcomplexes
$A,B$ of a simplicial set and an object $R$ of an abelian category admitting the coproducts
for chains, this is the connecting map $H_{n+1}(A\cup B;R)\to H_n(A\cap B;R)$ for $n\ge0$.
The intersection maps to the two pieces by the first inclusion and the negative second inclusion;
the two piece inclusions into the union have positive signs.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, pp. 149–150, for the integral singular Mayer–Vietoris sequence and its
signs. The construction on simplicial subcomplexes with coefficient objects is derived here. -/
def unionBoundary (n : ℕ) : ((A ⊔ B : X.Subcomplex).toSSet).homology R (n + 1) ⟶
    ((A ⊓ B : X.Subcomplex).toSSet).homology R n := (ses A B R).δ (n + 1) n rfl

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

private abbrev HF (k : ℕ) := HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) k
private abbrev piecesIso (k : ℕ) := (HF (C := C) k).mapBiprod ((chains R).obj A.toSSet)
  ((chains R).obj B.toSSet)
private abbrev first (k : ℕ) := biprod.lift (SSet.homologyMap (iA A B) R k)
  (-(SSet.homologyMap (iB A B) R k))
private abbrev second (k : ℕ) := biprod.desc (SSet.homologyMap (jA A B) R k)
  (SSet.homologyMap (jB A B) R k)

private lemma first_eq (k : ℕ) : homologyMap (seq A B R).f k ≫ (piecesIso A B R k).hom =
    first A B R k :=
  (biprod.map_lift_mapBiprod (HF k) _ _ (mI A B R) (-(mJ A B R))).trans
    (congrArg (biprod.lift (SSet.homologyMap (iA A B) R k)) ((HF k).map_neg (f := mJ A B R)))

private lemma second_eq (k : ℕ) : homologyMap (seq A B R).g k =
    (piecesIso A B R k).hom ≫ second A B R k :=
  (biprod.mapBiprod_hom_desc (HF k) _ _ (mL A B R) (mR A B R)).symm

/-- **Mayer–Vietoris exactness for a union of simplicial subcomplexes.** Let $A,B$ be
subcomplexes of a simplicial set and $R$ a coefficient object of an abelian category with
the required coproducts. For every $n\ge0$, the six terms from $H_{n+1}(A\cap B;R)$ through
$H_n(A\cup B;R)$ are exact at the four interior terms. The intersection map is the pair
of inclusions with signs $(+,-)$; the map out of the direct sum of the pieces is addition
of the inclusion maps. This last map is an epimorphism in degree zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, pp. 149–150, for the integral singular sequence. The simplicial-set
sequence with coefficient objects is derived here. -/
theorem unionMayerVietoris_exact (n : ℕ) :
    let a := fun k => biprod.lift (SSet.homologyMap (homOfLE (inf_le_left : A ⊓ B ≤ A)) R k)
      (-(SSet.homologyMap (homOfLE (inf_le_right : A ⊓ B ≤ B)) R k))
    let b := fun k => biprod.desc (SSet.homologyMap (homOfLE (le_sup_left : A ≤ A ⊔ B)) R k)
      (SSet.homologyMap (homOfLE (le_sup_right : B ≤ A ⊔ B)) R k)
    (ComposableArrows.mk₅ (a (n + 1)) (b (n + 1)) (unionBoundary A B R n) (a n) (b n)).Exact ∧
      Epi (b 0) := by
  let h := ses A B R
  let e : HomologySequence.composableArrows₅ h (n + 1) n rfl ≅
      ComposableArrows.mk₅ (first A B R (n + 1)) (second A B R (n + 1)) (unionBoundary A B R n)
        (first A B R n) (second A B R n) := by
    refine ComposableArrows.isoMk₅ (Iso.refl _) (piecesIso A B R (n + 1)) (Iso.refl _)
      (Iso.refl _) (piecesIso A B R n) (Iso.refl _) ?_ ?_ ?_ ?_ ?_
    · exact (first_eq A B R _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (second_eq A B R _)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (first_eq A B R _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (second_eq A B R _)
  refine ⟨ComposableArrows.exact_of_iso e (HomologySequence.composableArrows₅_exact h _ _ rfl), ?_⟩
  have : Epi (seq A B R).g := h.epi_g
  have he := epi_homologyMap_of_epi_of_not_rel (seq A B R).g 0 (by simp)
  have hep : Epi ((piecesIso A B R 0).hom ≫ second A B R 0) := second_eq A B R 0 ▸ he
  exact @epi_of_epi _ _ _ _ _ (piecesIso A B R 0).hom (second A B R 0) hep

private abbrev PB := SSetPair.of (iB A B)
private abbrev PU := SSetPair.of (jA A B)
private abbrev excMap := SSetPair.chainComplexMap (excisionInclusion A B) R
private lemma excIso : IsIso (excMap A B R) :=
  SSetPair.isIso_chainComplexMap_of_isPushout _ _ (square A B).flip

private def restore : ((union A B).chainComplex R) ⟶ (PB A B).chainComplex R := by
  have := excIso A B R
  exact (PU A B).chainComplexπ R ≫ inv (excMap A B R)

private lemma restore_right : mR A B R ≫ restore A B R = (PB A B).chainComplexπ R := by
  have h := SSetPair.relπ_naturality (excisionInclusion A B) R
  have := excIso A B R
  unfold restore
  erw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private lemma restore_left : mL A B R ≫ restore A B R = 0 := by
  unfold restore
  erw [← Category.assoc, (PU A B).chainComplex_condition R, zero_comp]

private def projectRight : seq A B R ⟶ (PB A B).chainComplexShortComplex R where
  τ₁ := -𝟙 _
  τ₂ := biprod.snd
  τ₃ := restore A B R
  comm₁₂ := by
    change (-𝟙 _) ≫ mJ A B R = biprod.lift (mI A B R) (-(mJ A B R)) ≫ biprod.snd
    simp
  comm₂₃ := by
    symm
    apply biprod.hom_ext'
    · change biprod.inl ≫ (biprod.desc _ _ ≫ _) = biprod.inl ≫ biprod.snd ≫ _
      erw [biprod.inl_desc_assoc, biprod.inl_snd_assoc, zero_comp, restore_left]
    · change biprod.inr ≫ (biprod.desc _ _ ≫ _) = biprod.inr ≫ biprod.snd ≫ _
      erw [biprod.inr_desc_assoc, biprod.inr_snd_assoc]
      exact restore_right A B R

private lemma restore_boundary (n : ℕ) :
    homologyMap (restore A B R) (n + 1) ≫ (PB A B).homologyδ R (n + 1) n =
      -unionBoundary A B R n := by
  let I := (inter A B).chainComplex R
  have h := HomologySequence.δ_naturality (projectRight A B R) (ses A B R)
    ((PB A B).shortExact_chainComplexShortComplex R) (n + 1) n rfl
  have hn : homologyMap (-𝟙 I) n = -𝟙 (I.homology n) :=
    (homologyMap_neg _ _).trans (congrArg Neg.neg (HomologicalComplex.homologyMap_id ..))
  change unionBoundary A B R n ≫ homologyMap (-𝟙 I) n = _ at h
  rw [hn, Preadditive.comp_neg, Category.comp_id] at h
  exact h.symm

/-- **Inverse excision through the second piece gives the negative Mayer–Vietoris boundary.**
Let $A,B$ be subcomplexes of a simplicial set and take coefficients in an object of an abelian
category with the coproducts for chains. From $H_{n+1}(A\cup B)$, pass to homology relative to
$A$, invert excision to obtain a class in $H_{n+1}(B,A\cap B)$, then take its pair boundary.
The composite is the negative of the boundary for the ordering $(A,B)$ for every $n\ge0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Corollary 2.24, p. 126, for CW excision; §2.2, p. 150, for the opposite
signs of the piece boundaries of an integral singular cycle. The identity of simplicial
homology morphisms with coefficient objects is derived here. -/
theorem unionExcision_boundary (n : ℕ) :
    (SSetPair.of (homOfLE (le_sup_left : A ≤ A ⊔ B))).homologyπ R (n + 1) ≫
      (unionExcisionIso A B R (n + 1)).inv ≫
      (SSetPair.of (homOfLE (inf_le_right : A ⊓ B ≤ B))).homologyδ R (n + 1) n =
        -unionBoundary A B R n := by
  let k := n + 1
  have hq := excIso A B R
  let H := HF (C := C) k
  have hi : H.map (inv (excMap A B R)) = (unionExcisionIso A B R k).inv := H.map_inv _
  have hr : homologyMap (restore A B R) k = (PU A B).homologyπ R k ≫
      (unionExcisionIso A B R k).inv := (H.map_comp _ _).trans (congrArg (_ ≫ ·) hi)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (PB A B).homologyδ R k n)
    hr.symm).trans (restore_boundary A B R n))

/-- **The Mayer–Vietoris boundary on a split simplicial cycle.** Let $A,B$ be subcomplexes
of a simplicial set, and take coefficients in an object of an abelian category with the
required coproducts. Let a union cycle $z$ in degree $n+1$ be the sum of chains from the two
pieces. If the boundary of the second chain is the image of an intersection cycle $w$, then
$\partial[z]=-[w]$ for the ordering $(A,B)$. The formula also holds for families of chains
parametrized by any object of the coefficient category.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 150, for the integral singular cycle formula with opposite signs on
the two pieces. The simplicial formula for coefficient objects and families is derived here. -/
theorem unionBoundary_split (n : ℕ) {T : C}
    (a : T ⟶ (A.toSSet.chainComplex R).X (n + 1)) (b : T ⟶ (B.toSSet.chainComplex R).X (n + 1))
    (w : T ⟶ ((A ⊓ B : X.Subcomplex).toSSet.chainComplex R).X n) :
    let U := (A ⊔ B : X.Subcomplex).toSSet.chainComplex R
    let I := (A ⊓ B : X.Subcomplex).toSSet.chainComplex R
    let z := a ≫ (SSet.chainComplexMap (homOfLE (le_sup_left : A ≤ A ⊔ B)) R).f (n + 1) +
      b ≫ (SSet.chainComplexMap (homOfLE (le_sup_right : B ≤ A ⊔ B)) R).f (n + 1)
    ∀ (hz : z ≫ U.d (n + 1) n = 0) (hw : w ≫ I.d n ((ComplexShape.down ℕ).next n) = 0),
      w ≫ (SSet.chainComplexMap (homOfLE (inf_le_right : A ⊓ B ≤ B)) R).f n =
        b ≫ (B.toSSet.chainComplex R).d (n + 1) n →
      U.liftCycles z n (by simp) hz ≫ U.homologyπ (n + 1) ≫ unionBoundary A B R n =
        -(I.liftCycles w _ rfl hw ≫ I.homologyπ n) := by
  intro U I z hz hw hb
  let k := n + 1
  let F := restore A B R
  have hj : z ≫ F.f k = b ≫ ((PB A B).chainComplexπ R).f k := by
    dsimp only [z]
    erw [Preadditive.add_comp, Category.assoc, Category.assoc, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, restore_left, restore_right, zero_f, comp_zero, zero_add]
  have hc : (z ≫ F.f k) ≫ ((PB A B).chainComplex R).d k n = 0 := by
    rw [Category.assoc, F.comm, ← Category.assoc, hz, zero_comp]
  have hd := ((PB A B).shortExact_chainComplexShortComplex R).δ_eq k n rfl (z ≫ F.f k) hc
    b hj.symm w hb _ rfl
  have he : U.liftCycles z n (by simp) hz ≫ U.homologyπ k ≫ homologyMap F k ≫
      (PB A B).homologyδ R k n = I.liftCycles w _ rfl hw ≫ I.homologyπ n := by
    erw [homologyπ_naturality_assoc, ← Category.assoc, liftCycles_comp_cyclesMap]
    exact hd
  apply neg_injective
  rw [neg_neg, ← Preadditive.comp_neg, ← Preadditive.comp_neg, ← restore_boundary]
  exact he

end SSet.Subcomplex
