/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The relative fundamental class of a closed disk

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  proof of Corollary 2.14, p. 114, Proposition 2.22, p. 124; §3.3, pp. 233–234, 253–254.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Metric Set ContinuousMap Topology

namespace AlgebraicTopology.DiskPair

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Use the existing boundary inclusion directly; no second disk-pair API.
set_option quotPrecheck false in
local notation "diskPair[" n "]" => TopPair.of (TopCat.diskBoundaryInclusion.{0} n)
  (Topology.IsEmbedding.inclusion (Metric.sphere_subset_closedBall
    (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1))).uliftMap

private instance contractible (n : ℕ) : ContractibleSpace diskPair[n].fst := by
  let := contractibleSpace_closedBall (x := (0 : E n)) (r := 1) zero_le_one
  exact Homeomorph.ulift.contractibleSpace

private instance emptyBoundary : IsEmpty diskPair[0].snd := by
  refine ⟨fun y => ?_⟩
  have h := mem_sphere_zero_iff_norm.mp y.down.2
  rw [Subsingleton.elim y.down.val 0, norm_zero] at h
  exact zero_ne_one h

variable (G : AddCommGrpCat.{0})

private def topIso : (n : ℕ) →
    (relativeSingularHomologyFunctor AddCommGrpCat G n).obj diskPair[n] ≅ G
  | 0 => (singularHomologyEmptyPairObjIso _ G diskPair[0] 0).symm ≪≫
      singularHomologyZeroIso_of_contractible _ G diskPair[0].fst
  | m + 1 => relativeSingularHomologyReducedIsoOfContractibleAmbient _ G diskPair[m + 1] m ≪≫
      reducedSphereHomologyIso G m

-- This coordinate fixes the orientation via the existing reduced sphere generator.
set_option backward.isDefEq.respectTransparency false in
private theorem topIso_inv_boundary (m : ℕ) :
    (topIso G (m + 1)).inv ≫ (relativeSingularBoundary AddCommGrpCat G m).app diskPair[m + 1] =
      reducedSphereFundamentalClassHom G m ≫
        (reducedSingularHomologyι AddCommGrpCat G m).app (TopCat.sphere m) := by
  let e := relativeSingularHomologyReducedIsoOfContractibleAmbient _ G diskPair[m + 1] m
  have h := relativeSingularHomologyReducedIsoOfContractibleAmbient_hom_ι _ G diskPair[m + 1] m
  change ((reducedSphereHomologyIso G m).inv ≫ e.inv) ≫ _ = _
  change e.hom ≫ _ = _ at h
  rw [Category.assoc, ← h, e.inv_hom_id_assoc]
  rfl

section Localization

open NormedSpace

variable {n : ℕ} (x : TopCat.ball.{0} n)

private abbrev punctured := ({TopCat.ballInclusion n x}ᶜ : Set (TopCat.disk.{0} n))

private lemma boundary_ne (z : TopCat.diskBoundary.{0} n) :
    TopCat.diskBoundaryInclusion n z ≠ TopCat.ballInclusion n x := by
  intro he
  have hz := mem_sphere_zero_iff_norm.mp z.down.2
  have hx := mem_ball_zero_iff.mp x.down.2
  have := congrArg (fun a : TopCat.disk.{0} n => ‖(a.down.1 : E n)‖) he
  change ‖(z.down.1 : E n)‖ = ‖(x.down.1 : E n)‖ at this
  linarith

/-- **Localization of the disk pair at an interior point.** For $x$ in the open unit disk,
the identity of $D^n$ and the inclusion of its boundary into $D^n\setminus\{x\}$ give the
map of pairs from $(D^n,\partial D^n)$ to $(D^n,D^n\setminus\{x\})$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 253, the local restrictions of the relative fundamental class. -/
def localization : diskPair[n] ⟶
    TopPair.ofSubset (X := TopCat.disk n) ({TopCat.ballInclusion n x}ᶜ) :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun z => ⟨TopCat.diskBoundaryInclusion n z, boundary_ne x z⟩,
    (TopCat.diskBoundaryInclusion n).hom.continuous.subtype_mk _⟩) rfl

-- The segment from y to the normalized direction y − x avoids x, even off center.
private lemma segment_ne {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a y : F} (ha : ‖a‖ < 1) (hy : y ≠ a) (t : unitInterval) :
    (1 - (t : ℝ)) • y + (t : ℝ) • normalize (y - a) ≠ a := by
  intro he
  let u := normalize (y - a)
  have hu : ‖u‖ = 1 := norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hy)
  have hnorm := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have h₁ := sub_nonneg.mpr t.2.2
  have h₂ := t.2.1
  have h : ((1 - (t : ℝ)) * ‖y - a‖ + t) • u = (t : ℝ) • a := calc
    _ = (1 - (t : ℝ)) • (y - a) + (t : ℝ) • u := by
      rw [add_smul, mul_smul, norm_smul_normalize]
    _ = ((1 - (t : ℝ)) • y + (t : ℝ) • u) - (1 - (t : ℝ)) • a := by rw [smul_sub]; abel
    _ = (t : ℝ) • a := by rw [he, sub_smul, one_smul]; abel
  have hn := congrArg norm h
  rw [norm_smul_of_nonneg (by positivity), hu, mul_one, norm_smul_of_nonneg h₂] at hn
  by_cases h₀ : (t : ℝ) = 0
  · exact hy (sub_eq_zero.mp (by simpa [h₀] using hn : y - a = 0))
  · nlinarith [mul_lt_mul_of_pos_left ha (lt_of_le_of_ne h₂ (Ne.symm h₀)),
      mul_nonneg h₁ hnorm.le]

private lemma radial_ne (y : punctured x) : y.val.down.val - x.down.val ≠ 0 := by
  intro he
  exact y.property (ULift.ext (Subtype.ext (sub_eq_zero.mp he)))

private def radial : C(punctured x, TopCat.diskBoundary n) where
  toFun y := ULift.up ⟨normalize (y.val.down.val - x.down.val),
    mem_sphere_zero_iff_norm.mpr (norm_normalize_eq_one_iff.mpr (radial_ne x y))⟩
  continuous_toFun := by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    unfold NormedSpace.normalize
    fun_prop (disch := exact fun y => norm_ne_zero_iff.mpr (radial_ne x y))

private lemma boundary_shift_ne (z : TopCat.diskBoundary.{0} n) (t : unitInterval) :
    z.down.val - (t : ℝ) • x.down.val ≠ 0 := by
  intro he
  have hz := mem_sphere_zero_iff_norm.mp z.down.2
  have hx := mem_ball_zero_iff.mp x.down.2
  have h := congrArg norm (sub_eq_zero.mp he)
  rw [norm_smul_of_nonneg t.2.1] at h
  nlinarith [mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg x.down.val)]

private def boundaryHomotopy :
    ((radial x).comp (TopPair.Hom.snd (localization x)).hom).Homotopy (ContinuousMap.id _) where
  toFun p := ULift.up ⟨normalize (p.2.down.val - (unitInterval.symm p.1 : ℝ) • x.down.val),
    mem_sphere_zero_iff_norm.mpr (norm_normalize_eq_one_iff.mpr
      (boundary_shift_ne x p.2 (unitInterval.symm p.1)))⟩
  continuous_toFun := by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    unfold NormedSpace.normalize
    fun_prop (disch := exact fun p =>
      norm_ne_zero_iff.mpr (boundary_shift_ne x p.2 (unitInterval.symm p.1)))
  map_zero_left z := by
    apply ULift.ext; apply Subtype.ext
    simp
    rfl
  map_one_left z := by
    apply ULift.ext; apply Subtype.ext
    simp [normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp z.down.2)]
    rfl

private def punctureHomotopy :
    (ContinuousMap.id (punctured x)).Homotopy ((TopPair.Hom.snd (localization x)).hom.comp
      (radial x)) where
  toFun p := ⟨ULift.up ⟨(1 - (p.1 : ℝ)) • p.2.val.down.val +
    (p.1 : ℝ) • normalize (p.2.val.down.val - x.down.val),
    convex_closedBall (0 : E n) 1 p.2.val.down.2 (sphere_subset_closedBall
      (mem_sphere_zero_iff_norm.mpr (norm_normalize_eq_one_iff.mpr (radial_ne x p.2))))
      (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩,
    fun he => segment_ne (mem_ball_zero_iff.mp x.down.2)
      (sub_ne_zero.mp (radial_ne x p.2)) p.1 (congrArg (fun y : TopCat.disk n => y.down.val) he)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    unfold NormedSpace.normalize
    fun_prop (disch := exact fun p => norm_ne_zero_iff.mpr (radial_ne x p.2))
  map_zero_left y := by apply Subtype.ext; apply ULift.ext; apply Subtype.ext; simp
  map_one_left y := by
    apply Subtype.ext; apply ULift.ext; apply Subtype.ext
    simp
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Restriction of a relative disk class to an interior point.** For any $n\ge 0$ and
interior point $x$ of the unit disk, the inclusion of pairs induces an isomorphism from
$H_n(D^n,\partial D^n;V)$ to $H_n(D^n,D^n\setminus\{x\};V)$ for any coefficient object
$V$ of an abelian category admitting coproducts indexed by the singular simplices.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 233–234 and 253, for local orientations and restriction of the
relative fundamental class; the disk restriction isomorphism with arbitrary coefficients is
derived here, as is its form for coefficients in any abelian category with small coproducts. -/
theorem isIso_localization {C : Type*} [Category C] [Abelian C] [HasCoproducts.{0} C] (V : C) :
    IsIso ((relativeSingularHomologyFunctor C V n).map (localization x)) := by
  cases n with
  | zero =>
    let Q := TopPair.ofSubset (X := TopCat.disk 0) ({TopCat.ballInclusion 0 x}ᶜ)
    have : Subsingleton (TopCat.disk.{0} 0) := inferInstanceAs
      (Subsingleton (ULift.{0} (closedBall (0 : E 0) 1)))
    have : IsEmpty Q.snd := ⟨fun y => y.2 (Subsingleton.elim ..)⟩
    have h := singularHomologyPairQuotientMap_naturality C V 0 (localization x)
    change (singularHomologyEmptyPairObjIso C V diskPair[0] 0).hom ≫ _ =
      ((singularHomologyFunctor.{0} C 0).obj V).map (𝟙 (TopCat.disk.{0} 0)) ≫
        (singularHomologyEmptyPairObjIso C V Q 0).hom at h
    rw [((singularHomologyFunctor.{0} C 0).obj V).map_id (TopCat.disk.{0} 0),
      Category.id_comp] at h
    exact IsIso.of_isIso_fac_left h
  | succ m =>
    let f := localization x
    let Q := TopPair.ofSubset (X := TopCat.disk (m + 1)) ({TopCat.ballInclusion (m + 1) x}ᶜ)
    have : ContractibleSpace Q.fst := contractible (m + 1)
    let e := reducedSingularHomologyMapIso C m (TopPair.Hom.snd f)
      (TopCat.ofHom (radial x)) (boundaryHomotopy x) (punctureHomotopy x).symm V
    have h := relativeSingularHomologyReducedIsoOfContractibleAmbient_hom_naturality V f m
    let a := relativeSingularHomologyReducedIsoOfContractibleAmbient C V diskPair[m + 1] m
    let b := relativeSingularHomologyReducedIsoOfContractibleAmbient C V Q m
    change _ ≫ b.hom = a.hom ≫ e.hom at h
    exact IsIso.of_isIso_fac_right h

/-- **An integral relative fundamental class of the standard disk.** For $n\ge 0$ take the
class in $H_n(D^n,\partial D^n;\mathbb Z)$ corresponding to one in the disk coordinate,
normalized in positive dimension by the reduced boundary sphere coordinate.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 253, for the relative fundamental class of an oriented compact
manifold with boundary; this choice of disk coordinate specifies an orientation. -/
def integralClass (n : ℕ) :
    (relativeSingularHomologyFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) n).obj diskPair[n] :=
  (topIso (AddCommGrpCat.of ℤ) n).inv 1

/-- **Boundary of the integral relative disk class.** For $m\ge 0$, the connecting map sends
this class in $H_{m+1}(D^{m+1},S^m;\mathbb Z)$ to the ordinary image of the standard reduced
fundamental class of $S^m$ in $H_m(S^m;\mathbb Z)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, proof of Corollary 2.14, p. 114, and §3.3, Exercise 31, p. 260, for
the boundary of a relative fundamental class. -/
theorem boundary_integralClass (m : ℕ) :
    (relativeSingularBoundary AddCommGrpCat (AddCommGrpCat.of ℤ) m).app diskPair[m + 1]
        (integralClass (m + 1)) =
      (reducedSingularHomologyι AddCommGrpCat (AddCommGrpCat.of ℤ) m).app (TopCat.sphere m)
        (reducedSphereFundamentalClassHom (AddCommGrpCat.of ℤ) m 1) :=
  ConcreteCategory.congr_hom (topIso_inv_boundary (AddCommGrpCat.of ℤ) m) (1 : ℤ)

/-- **The disk class gives a generator at every interior point.** For every interior point
$x$ of $D^n$, $n\ge 0$, the integer multiples of the restriction of the relative disk class
to $H_n(D^n,D^n\setminus\{x\};\mathbb Z)$ parametrize that group bijectively.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 253, for the defining local property of a relative fundamental class. -/
theorem bijective_zsmul_localization_integralClass : Function.Bijective (fun z : ℤ => z •
    ((relativeSingularHomologyFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) n).map (localization x))
      (integralClass n)) := by
  have := isIso_localization x (AddCommGrpCat.of ℤ)
  let f := (topIso (AddCommGrpCat.of ℤ) n).inv ≫
    (relativeSingularHomologyFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) n).map (localization x)
  have hf := (ConcreteCategory.bijective_of_isIso ((relativeSingularHomologyFunctor
    AddCommGrpCat (AddCommGrpCat.of ℤ) n).map (localization x))).comp
    (ConcreteCategory.bijective_of_isIso (topIso (AddCommGrpCat.of ℤ) n).inv)
  change Function.Bijective f.hom at hf
  have he (z : ℤ) : z • f.hom 1 = f.hom z := by
    rw [← map_zsmul, zsmul_eq_mul, mul_one]
    rfl
  change Function.Bijective (fun z : ℤ => z • f.hom 1)
  simp only [he]
  exact hf

/-- **A prescribed local generator fixes a relative fundamental class of the disk.** Let
$x$ be any interior point of the closed $n$-disk and let $R$ be a commutative ring with
identity. For each basis generator $g$ of $H_n(D^n,D^n\setminus\{x\};R)$, there is exactly
one $c\in H_n(D^n,\partial D^n;R)$ restricting to $g$ at $x$ and to a basis generator at
every interior point. A basis generator means an element whose scalar multiples parametrize
the module bijectively.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 233–235 (orientations and ball restrictions) and p. 253 before
Theorem 3.43 (relative fundamental class); the one-point normalization for a disk is
derived here. -/
theorem existsUnique_of_localGenerator (R : Type) [CommRing R] :
    let F := relativeSingularHomologyFunctor.{0} (ModuleCat.{0} R) (ModuleCat.of R R) n
    ∀ g : F.obj (TopPair.ofSubset (X := TopCat.disk n) ({TopCat.ballInclusion n x}ᶜ)),
      Function.Bijective (fun r : R => r • g) →
      ∃! c : F.obj diskPair[n], (F.map (localization x)).hom c = g ∧
        ∀ y : TopCat.ball.{0} n, Function.Bijective (fun r : R =>
          r • (F.map (localization y)).hom c) := by
  intro F g hg
  have hi (y : TopCat.ball.{0} n) : IsIso (F.map (localization y)) :=
    isIso_localization y (ModuleCat.of R R)
  let e (y : TopCat.ball.{0} n) := (asIso (F.map (localization y))).toLinearEquiv
  let c := (e x).symm g
  refine ⟨c, ⟨(e x).apply_symm_apply g, ?_⟩, ?_⟩
  · intro y
    have h := (e y).bijective.comp ((e x).symm.bijective.comp hg)
    change Function.Bijective (fun r : R => r • e y c)
    simpa only [Function.comp_def, map_smul] using h
  · intro a ha
    exact (e x).injective (ha.1.trans ((e x).apply_symm_apply g).symm)

end Localization

end AlgebraicTopology.DiskPair
