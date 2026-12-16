/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.EilenbergSteenrod
public import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanLocal
public import MathlibExt.Topology.Category.TopCat.Subspace
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerHomotopy
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.HomotopyInvariance
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maps of Euclidean pairs and their homology

Pairs `(ℝˢ, A)`, maps of such pairs given by continuous self-maps of `ℝˢ` sending `A` into `B`,
and the homotopy invariance of the maps they induce on integral relative singular homology in
degree `s`. These are the ingredients of a local degree for maps `ℝˢ → ℝˢ`.

## References

* [A. Hatcher, *Algebraic Topology* (§2.1, Proposition 2.19, p. 118)][hatcher2022online]
* [A. Hatcher, *Algebraic Topology* (§2.1, proof of Theorem 2.26, p. 126)][hatcher2022online]
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology AlgebraicTopology

namespace MathlibExt.AlgebraicTopology.EuclideanPair

variable {s : ℕ}

/-- **The Euclidean pair `(ℝˢ, A)`.** For `s : ℕ` and a subset `A` of
`ℝˢ = EuclideanSpace ℝ (Fin s)`, the topological pair of `ℝˢ` and its subspace `A`.

Source: introduced here. -/
abbrev subPair (s : ℕ) (A : Set (EuclideanSpace ℝ (Fin s))) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (EuclideanSpace ℝ (Fin s))) A

/-- **Integral relative singular homology in degree `s`.** For `s : ℕ`, the functor sending a
topological pair `(X, A)` to its relative singular homology group `H_s(X, A; ℤ)` in degree `s`
with integer coefficients.

Source: introduced here. -/
abbrev Hs (s : ℕ) : TopPair.{0} ⥤ AddCommGrpCat.{0} :=
  relativeSingularHomologyFunctor AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) s

/-- **The map of Euclidean pairs induced by a self-map.** A continuous map `f : ℝˢ → ℝˢ` that sends
`A` into `B`, as a map of pairs `(ℝˢ, A) → (ℝˢ, B)`.

Source: introduced here. -/
def pairMap (f : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    {A B : Set (EuclideanSpace ℝ (Fin s))} (h : MapsTo f A B) : subPair s A ⟶ subPair s B :=
  TopPair.ofHom (TopCat.ofHom f) (TopCat.subspaceMap (TopCat.ofHom f) h) (by ext; rfl)

/-- **Homotopy invariance for maps of Euclidean pairs.** If `H` is a homotopy between continuous
maps `f, g : ℝˢ → ℝˢ` that sends `A` into `B` at every time, and `f` and `g` send `A` into `B`,
then `f` and `g` induce the same map `H_s(ℝˢ, A; ℤ) → H_s(ℝˢ, B; ℤ)`.

Source: [A. Hatcher, *Algebraic Topology* (§2.1, Proposition 2.19, p. 118)][hatcher2022online],
in degree `s` with integer coefficients. -/
theorem Hs_map_eq_of_homotopy {f g : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s))}
    (H : ContinuousMap.Homotopy f g) {A B : Set (EuclideanSpace ℝ (Fin s))}
    (h : ∀ t, MapsTo (fun y => H (t, y)) A B) (hf : MapsTo f A B) (hg : MapsTo g A B) :
    (Hs s).map (pairMap f hf) = (Hs s).map (pairMap g hg) := by
  let Hsnd : ContinuousMap.Homotopy (TopCat.subspaceMap (TopCat.ofHom f) hf).hom
      (TopCat.subspaceMap (TopCat.ofHom g) hg).hom :=
    { toFun := fun p => ⟨H (p.1, p.2.1), h p.1 p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun a => Subtype.ext (by simp; rfl)
      map_one_left := fun a => Subtype.ext (by simp; rfl) }
  exact relativeSingularHomologyFunctor_map_eq_of_homotopy (AddCommGrpCat.of ℤ)
    { fst := H, snd := Hsnd, w := by ext; rfl } s

/- Integer-graded singular homology data with integral coefficients. -/
private abbrev intData : TopPair.HomologyTheoryData.{0} AddCommGrpCat.{0} :=
  singularHomologyIntData AddCommGrpCat.{0} (AddCommGrpCat.of ℤ)

/- Degree-`s` relative homology agrees with the integer-graded theory in degree `s`. -/
private abbrev intIso (s : ℕ) : intData.Hₚ (s : ℤ) ≅ Hs s :=
  relativeSingularHomologyNatToIntIso AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) s

/-- **The homology of a pair `(X, X)` vanishes.** For `s : ℕ` and every topological space `X`, the
relative homology group `H_s(X, X; ℤ)` is zero.

Source: derived here. -/
theorem isZero_Hs_diag (s : ℕ) (X : TopCat.{0}) : IsZero ((Hs s).obj (TopPair.diag.obj X)) :=
  (TopPair.HomologyTheoryData.IsExact.isZero_relative_diag intData (s : ℤ) X).of_iso
    ((intIso s).app _).symm

/-- **The punctured pair inside `univ`.** For `x ∈ ℝˢ`, the isomorphism of pairs between
`(ℝˢ, ℝˢ ∖ {x})` and `(univ, univ ∖ {x})`, where `univ` is `ℝˢ` viewed as a subspace of itself.

Source: introduced here. -/
def pairIsoUniv (x : EuclideanSpace ℝ (Fin s)) :
    subPair s {x}ᶜ ≅ TopPair.ofSubset (X := TopCat.of (univ : Set (EuclideanSpace ℝ (Fin s))))
      ({⟨x, trivial⟩}ᶜ : Set (univ : Set (EuclideanSpace ℝ (Fin s)))) :=
  MorphismProperty.Arrow.isoMk
    (TopCat.isoOfHomeo
      { toFun := fun y => ⟨⟨y.1, trivial⟩, fun h => y.2 (congrArg Subtype.val h)⟩
        invFun := fun y => ⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop })
    (TopCat.isoOfHomeo (Homeomorph.Set.univ _).symm)
    (by ext; rfl)

/-- **The local homology of `ℝˢ` at a point is `ℤ`.** For `x ∈ ℝˢ`, an isomorphism
`H_s(ℝˢ, ℝˢ ∖ {x}; ℤ) ≅ ℤ`.

Source: [A. Hatcher, *Algebraic Topology* (§2.1, proof of Theorem 2.26, p. 126)][hatcher2022online].
-/
def punctureIso (x : EuclideanSpace ℝ (Fin s)) :
    (Hs s).obj (subPair s {x}ᶜ) ≅ AddCommGrpCat.of ℤ :=
  (Hs s).mapIso (pairIsoUniv x) ≪≫
    openEuclideanLocalHomologyIso (AddCommGrpCat.of ℤ) s s isOpen_univ ⟨x, trivial⟩ ≪≫
    eqToIso (ite_eq_left_iff.2 fun h => absurd rfl h)

/- The radial map `y ↦ p + λ(t, y) (y - p)` between the identity at time `1` and the radial
projection onto the sphere of radius `R + 1` at time `0`. -/
private def radialMap (p : EuclideanSpace ℝ (Fin s)) (R : ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin s) :=
  p + ((1 - t) * (R + 1) / ‖y - p‖ + t) • (y - p)

private theorem norm_radialMap_sub {p y : EuclideanSpace ℝ (Fin s)} (hy : y ≠ p) (R : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hR : 0 ≤ R) :
    ‖radialMap p R t y - p‖ = (1 - t) * (R + 1) + t * ‖y - p‖ := by
  have hn : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  rw [radialMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
    have : 0 ≤ (1 - t) * (R + 1) / ‖y - p‖ := div_nonneg (mul_nonneg (by linarith) (by linarith))
      hn.le
    linarith)]
  field_simp

/- Continuity of a radial map along a continuous path of times and points avoiding `p`. -/
private theorem continuous_radialMap_comp {X : Type*} [TopologicalSpace X]
    (p : EuclideanSpace ℝ (Fin s))
    (R : ℝ) {τ : X → ℝ} {g : X → EuclideanSpace ℝ (Fin s)} (hτ : Continuous τ)
    (hg : Continuous g) (hgp : ∀ x, g x ≠ p) :
    Continuous fun x => radialMap p R (τ x) (g x) := by
  have hn : ∀ x, ‖g x - p‖ ≠ 0 := fun x => norm_ne_zero_iff.2 (sub_ne_zero.2 (hgp x))
  unfold radialMap
  fun_prop (disch := first | exact hn | exact fun x => hn x | (intro x; exact hn x))

private theorem radial_coeff_gt {R a t : ℝ} (ha : R < a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    R < (1 - t) * (R + 1) + t * a := by
  rcases lt_or_eq_of_le ht1 with ht | rfl
  · nlinarith [mul_nonneg ht0 (sub_nonneg.2 ha.le)]
  · linarith

private theorem ne_of_mem_compl_closedBall {p y : EuclideanSpace ℝ (Fin s)} {R : ℝ} (hR : 0 ≤ R)
    (hy : y ∈ (Metric.closedBall p R)ᶜ) : y ≠ p := by
  rintro rfl
  exact hy (Metric.mem_closedBall_self hR)

private theorem radialMap_mem_compl_closedBall {p y : EuclideanSpace ℝ (Fin s)} {R t : ℝ}
    (hR : 0 ≤ R)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : y ∈ (Metric.closedBall p R)ᶜ ∨ (y ≠ p ∧ t = 0)) :
    radialMap p R t y ∈ (Metric.closedBall p R)ᶜ := by
  have hyp : y ≠ p := by
    rcases hy with hy | hy
    · exact ne_of_mem_compl_closedBall hR hy
    · exact hy.1
  have := norm_radialMap_sub hyp R ht0 ht1 hR
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le, this]
  rcases hy with hy | ⟨_, rfl⟩
  · rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm] at hy
    exact radial_coeff_gt hy ht0 ht1
  · simp

private theorem radialMap_ne {p y : EuclideanSpace ℝ (Fin s)} {R t : ℝ} (hR : 0 ≤ R) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hy : y ≠ p) : radialMap p R t y ≠ p := by
  have := norm_radialMap_sub hy R ht0 ht1 hR
  have hq : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  intro h
  rw [h, sub_self, norm_zero] at this
  nlinarith [mul_nonneg ht0 hq.le, mul_nonneg (sub_nonneg.2 ht1) (by linarith : (0 : ℝ) ≤ R + 1)]

/- The radial projection `ℝˢ ∖ {p} → ℝˢ ∖ closedBall p R` onto the sphere of radius `R + 1`. -/
private def radialProj (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 ≤ R) :
    C(({p}ᶜ : Set (EuclideanSpace ℝ (Fin s))),
      ((Metric.closedBall p R)ᶜ : Set (EuclideanSpace ℝ (Fin s)))) where
  toFun y := ⟨radialMap p R 0 y.1,
    radialMap_mem_compl_closedBall hR le_rfl zero_le_one (Or.inr ⟨y.2, rfl⟩)⟩
  continuous_toFun := (continuous_radialMap_comp p R continuous_const continuous_subtype_val
      (fun y => y.2)).subtype_mk _

/-- **The inclusion `ℝˢ ∖ closedBall p R → ℝˢ ∖ {p}`.** For `p ∈ ℝˢ` and `R ≥ 0`, the inclusion of
the complement of the closed ball of radius `R` about `p` into the complement of `{p}`, as a
continuous map.

Source: introduced here. -/
def ballComplIncl (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 ≤ R) :
    C(((Metric.closedBall p R)ᶜ : Set (EuclideanSpace ℝ (Fin s))),
      ({p}ᶜ : Set (EuclideanSpace ℝ (Fin s)))) where
  toFun y := ⟨y.1, by exact ne_of_mem_compl_closedBall hR y.2⟩

/- The radial homotopy from `radialProj ∘ ballComplIncl` to the identity. -/
private def radialHomotopyLeft (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousMap.Homotopy ((radialProj p hR).comp (ballComplIncl p hR)) (ContinuousMap.id _) where
  toFun q := ⟨radialMap p R q.1 q.2.1,
    radialMap_mem_compl_closedBall hR q.1.2.1 q.1.2.2 (Or.inl q.2.2)⟩
  continuous_toFun := (continuous_radialMap_comp p R
    (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)
    (fun q => ne_of_mem_compl_closedBall hR q.2.2)).subtype_mk _
  map_zero_left _ := rfl
  map_one_left _ := Subtype.ext (by simp [radialMap])

/- The radial homotopy from `ballComplIncl ∘ radialProj` to the identity. -/
private def radialHomotopyRight (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousMap.Homotopy ((ballComplIncl p hR).comp (radialProj p hR)) (ContinuousMap.id _) where
  toFun q := ⟨radialMap p R q.1 q.2.1, radialMap_ne hR q.1.2.1 q.1.2.2 q.2.2⟩
  continuous_toFun := (continuous_radialMap_comp p R
    (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd) (fun q => q.2.2)).subtype_mk _
  map_zero_left _ := rfl
  map_one_left _ := Subtype.ext (by simp [radialMap])

/- **The radial homotopy equivalence** `ℝˢ ∖ closedBall p R ≃ ℝˢ ∖ {p}`, whose forward map is
the inclusion. -/
private def radialHomotopyEquiv (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousMap.HomotopyEquiv ((Metric.closedBall p R)ᶜ : Set (EuclideanSpace ℝ (Fin s)))
      ({p}ᶜ : Set (EuclideanSpace ℝ (Fin s))) where
  toFun := ballComplIncl p hR
  invFun := radialProj p hR
  left_inv := ⟨radialHomotopyLeft p hR⟩
  right_inv := ⟨radialHomotopyRight p hR⟩

/-- **The identity of `ℝˢ` as a map of pairs out of the complement of a ball.** For `p ∈ ℝˢ` and
`R ≥ 0`, the identity of `ℝˢ` as a map of pairs `(ℝˢ, ℝˢ ∖ closedBall p R) → (ℝˢ, ℝˢ ∖ {p})`.

Source: introduced here. -/
def ballIncl (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 ≤ R) :
    subPair s (Metric.closedBall p R)ᶜ ⟶ subPair s {p}ᶜ :=
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.id _)) (TopCat.ofHom (ballComplIncl p hR))
    (by ext; rfl)

/-- **Excision of a ball.** For `p ∈ ℝˢ` and `R ≥ 0`, the identity of `ℝˢ` induces an isomorphism
`H_s(ℝˢ, ℝˢ ∖ closedBall p R; ℤ) ≅ H_s(ℝˢ, ℝˢ ∖ {p}; ℤ)`.

Source: derived here, from the long exact sequences of the two pairs and the radial homotopy
equivalence `ℝˢ ∖ closedBall p R ≃ ℝˢ ∖ {p}`. -/
theorem isIso_Hs_map_ballIncl (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 ≤ R) :
    IsIso ((Hs s).map (ballIncl p hR)) := by
  have hsnd : TopPair.Hom.snd (ballIncl p hR) = TopCat.ofHom (radialHomotopyEquiv p hR).toFun :=
    rfl
  have hfst : IsIso (TopPair.Hom.fst (ballIncl p hR)) := by
    change IsIso (TopCat.ofHom (ContinuousMap.id (EuclideanSpace ℝ (Fin s))))
    rw [TopCat.ofHom_id]
    infer_instance
  have h1 : ∀ n, IsIso ((intData.H n).map (TopPair.Hom.snd (ballIncl p hR))) := fun n => by
    rw [hsnd]
    exact (intData.absoluteIsoOfHomotopyEquiv
      (X := TopCat.of ((Metric.closedBall p R)ᶜ : Set (EuclideanSpace ℝ (Fin s))))
      (Y := TopCat.of ({p}ᶜ : Set (EuclideanSpace ℝ (Fin s))))
      (radialHomotopyEquiv p hR) n).isIso_hom
  have h2 : ∀ n, IsIso ((intData.H n).map (TopPair.Hom.fst (ballIncl p hR))) := fun n =>
    Functor.map_isIso _ _
  have := h1 (s : ℤ)
  have := h1 ((s : ℤ) - 1)
  have := h2 (s : ℤ)
  have := h2 ((s : ℤ) - 1)
  have := TopPair.HomologyTheoryData.IsExact.isIso_relativeMap_of_isIso_absoluteMaps intData
    (s : ℤ) (ballIncl p hR)
  exact (NatIso.isIso_map_iff (intIso s) _).1 this

end MathlibExt.AlgebraicTopology.EuclideanPair
