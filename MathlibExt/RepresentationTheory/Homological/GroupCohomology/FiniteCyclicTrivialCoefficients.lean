/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientQuotients

/-!
# Arbitrary positive cyclic order and trivial coefficients over a commutative ring

For the trivial action of Cₙ, the actual generator difference is zero and
the actual norm is multiplication by n. Thus odd classes are the n-torsion
coefficients, while positive even classes are coefficients modulo actual
n-multiples. These are native group-cohomology classes, and every module
morphism acts by its original coefficient map in both formulas.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

lemma coefficientDifference_of_trivial (g : G) (A : Rep k G) [A.IsTrivial] :
    coefficientDifference g A = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change A.ρ g x - x = 0
  rw [Representation.isTrivial_apply, sub_self]

lemma coefficientNorm_of_trivial (A : Rep k G) [A.IsTrivial] :
    coefficientNorm A = (Fintype.card G : ℕ) • (𝟙 (ModuleCat.of k A.V)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [coefficientNorm_apply, Representation.isTrivial_apply, Finset.sum_const,
    Finset.card_univ, ModuleCat.hom_nsmul, LinearMap.smul_apply, ModuleCat.hom_id,
    LinearMap.id_apply]

end Rep.FiniteCyclicGroup

namespace Rep.FiniteCyclicGroup.PositiveOrder

variable {k : Type u} [CommRing k] (n : ℕ) [NeZero n]

abbrev trivialCoefficientRep (V : ModuleCat.{u} k) : Rep k (Group n) :=
  (Rep.trivialFunctor k (Group n)).obj V

lemma trivialNorm_apply (V : ModuleCat.{u} k) (x : V) :
    (coefficientNorm (trivialCoefficientRep n V)).hom x = (n : ℕ) • x := by
  change (∑ _ : Group n, x) = (n : ℕ) • x
  simp only [Finset.sum_const, Finset.card_univ, group_card]

/-- A coefficient killed by n is an actual cocycle for the odd periodic differential. -/
def trivialOddCycle (V : ModuleCat.{u} k) (x : V) (hx : (n : ℕ) • x = 0) :
    oddCoefficientCycles (trivialCoefficientRep n V) :=
  ⟨x, by
    change (coefficientNorm (trivialCoefficientRep n V)).hom x = 0
    rw [trivialNorm_apply]
    exact hx⟩

/-- Every coefficient is fixed by the actual trivial generator action. -/
def trivialEvenCycle (V : ModuleCat.{u} k) (x : V) :
    evenCoefficientCycles (generator n) (trivialCoefficientRep n V) :=
  ⟨x, by
    change (coefficientDifference (generator n) (trivialCoefficientRep n V)).hom x = 0
    rw [coefficientDifference_of_trivial]
    rfl⟩

/-- The native odd cohomology class of an actual n-torsion coefficient. -/
def trivialOddClass (V : ModuleCat.{u} k) (d : ℕ) (hd : Odd d)
    (x : V) (hx : (n : ℕ) • x = 0) : groupCohomology (trivialCoefficientRep n V) d :=
  (oddClassProjection (generator n) (generator_generates n) (trivialCoefficientRep n V) d hd).hom
    (trivialOddCycle n V x hx)

/-- The native positive even cohomology class of an actual coefficient. -/
def trivialEvenClass (V : ModuleCat.{u} k) (d : ℕ) [NeZero d] (hd : Even d)
    (x : V) : groupCohomology (trivialCoefficientRep n V) d :=
  (evenClassProjection (generator n) (generator_generates n) (trivialCoefficientRep n V) d hd).hom
    (trivialEvenCycle n V x)

/-- Odd classes retain their n-torsion coefficient without a boundary quotient loss. -/
lemma trivialOddClass_eq_zero_iff (V : ModuleCat.{u} k) (d : ℕ) (hd : Odd d)
    (x : V) (hx : (n : ℕ) • x = 0) :
    trivialOddClass n V d hd x hx = 0 ↔ x = 0 := by
  rw [trivialOddClass, oddClassProjection_eq_zero_iff]
  simp only [coefficientDifference_of_trivial, ModuleCat.hom_zero, LinearMap.range_zero,
    Submodule.mem_bot]

/-- Positive even vanishing is precisely actual divisibility by n in the coefficient module. -/
lemma trivialEvenClass_eq_zero_iff (V : ModuleCat.{u} k) (d : ℕ) [NeZero d] (hd : Even d)
    (x : V) : trivialEvenClass n V d hd x = 0 ↔ ∃ y : V, (n : ℕ) • y = x := by
  rw [trivialEvenClass, evenClassProjection_eq_zero_iff]
  change x ∈ (coefficientNorm (trivialCoefficientRep n V)).hom.range ↔ _
  simp only [LinearMap.mem_range, trivialNorm_apply]

lemma trivialOddClass_eq_iff (V : ModuleCat.{u} k) (d : ℕ) (hd : Odd d)
    (x y : V) (hx : (n : ℕ) • x = 0) (hy : (n : ℕ) • y = 0) :
    trivialOddClass n V d hd x hx = trivialOddClass n V d hd y hy ↔ x = y := by
  rw [trivialOddClass, trivialOddClass, oddClassProjection_eq_iff]
  simp only [coefficientDifference_of_trivial, ModuleCat.hom_zero, LinearMap.range_zero,
    Submodule.mem_bot, sub_eq_zero]

lemma trivialEvenClass_eq_iff (V : ModuleCat.{u} k) (d : ℕ) [NeZero d] (hd : Even d)
    (x y : V) :
    trivialEvenClass n V d hd x = trivialEvenClass n V d hd y ↔
      ∃ a : V, (n : ℕ) • a = x - y := by
  rw [trivialEvenClass, trivialEvenClass, evenClassProjection_eq_iff]
  change x - y ∈ (coefficientNorm (trivialCoefficientRep n V)).hom.range ↔ _
  simp only [LinearMap.mem_range, trivialNorm_apply]

/-- Every actual coefficient map retains the odd coefficient before any reading. -/
lemma trivialOddClass_coefficient {V W : ModuleCat.{u} k} (f : V ⟶ W)
    (d : ℕ) (hd : Odd d) (x : V) (hx : (n : ℕ) • x = 0) :
    groupCohomology.map (MonoidHom.id (Group n)) ((Rep.trivialFunctor k (Group n)).map f) d
        (trivialOddClass n V d hd x hx) =
      trivialOddClass n W d hd (f.hom x)
        (by rw [← f.hom.map_nsmul x n, hx, map_zero]) := by
  let φ := (Rep.trivialFunctor k (Group n)).map f
  have hx' : (n : ℕ) • f.hom x = 0 := by rw [← f.hom.map_nsmul x n, hx, map_zero]
  have hcycles : (oddCoefficientCyclesMap (generator n) φ).hom (trivialOddCycle n V x hx) =
      trivialOddCycle n W (f.hom x) hx' := by
    apply Subtype.ext
    exact oddCoefficientCyclesMap_apply _ _ _
  have h := congrArg
    (fun a : oddCoefficientCycles (trivialCoefficientRep n V) ⟶
      groupCohomology (trivialCoefficientRep n W) d => a.hom (trivialOddCycle n V x hx))
    (oddClassProjection_naturality (generator n) (generator_generates n) φ d hd)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hcycles, trivialOddClass] using h

/-- Every actual coefficient map retains the even coefficient modulo actual n-multiples. -/
lemma trivialEvenClass_coefficient {V W : ModuleCat.{u} k} (f : V ⟶ W)
    (d : ℕ) [NeZero d] (hd : Even d) (x : V) :
    groupCohomology.map (MonoidHom.id (Group n)) ((Rep.trivialFunctor k (Group n)).map f) d
        (trivialEvenClass n V d hd x) = trivialEvenClass n W d hd (f.hom x) := by
  let φ := (Rep.trivialFunctor k (Group n)).map f
  have hcycles : (evenCoefficientCyclesMap (generator n) φ).hom (trivialEvenCycle n V x) =
      trivialEvenCycle n W (f.hom x) := by
    apply Subtype.ext
    exact evenCoefficientCyclesMap_apply _ _ _
  have h := congrArg
    (fun a : evenCoefficientCycles (generator n) (trivialCoefficientRep n V) ⟶
      groupCohomology (trivialCoefficientRep n W) d => a.hom (trivialEvenCycle n V x))
    (evenClassProjection_naturality (generator n) (generator_generates n) φ d hd)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hcycles, trivialEvenClass] using h

/-- Multiplication by the cyclic order has zero actual odd cohomology map. -/
lemma trivialCoefficient_scale_order_odd_zero (V : ModuleCat.{u} k) (d : ℕ) (hd : Odd d) :
    groupCohomology.map (MonoidHom.id (Group n))
      ((Rep.trivialFunctor k (Group n)).map ((n : ℕ) • 𝟙 V)) d = 0 := by
  let φ := (Rep.trivialFunctor k (Group n)).map ((n : ℕ) • 𝟙 V)
  apply (cancel_epi (oddClassProjection (generator n) (generator_generates n)
    (trivialCoefficientRep n V) d hd)).1
  rw [oddClassProjection_naturality]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : (n : ℕ) • x.val = 0 := by
    have h := LinearMap.mem_ker.mp x.property
    simpa only [trivialNorm_apply] using h
  have hzero : (oddCoefficientCyclesMap (generator n) φ).hom x = 0 := by
    apply Subtype.ext
    rw [oddCoefficientCyclesMap_apply]
    change ((n : ℕ) • 𝟙 V).hom x.val = 0
    simpa only [ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply,
      LinearMap.id_apply] using hx
  change (oddClassProjection (generator n) (generator_generates n)
    (trivialCoefficientRep n V) d hd).hom ((oddCoefficientCyclesMap (generator n) φ).hom x) = 0
  rw [hzero, map_zero]

/-- Multiplication by the cyclic order has zero actual positive even cohomology map. -/
lemma trivialCoefficient_scale_order_even_zero (V : ModuleCat.{u} k)
    (d : ℕ) [NeZero d] (hd : Even d) :
    groupCohomology.map (MonoidHom.id (Group n))
      ((Rep.trivialFunctor k (Group n)).map ((n : ℕ) • 𝟙 V)) d = 0 := by
  let φ := (Rep.trivialFunctor k (Group n)).map ((n : ℕ) • 𝟙 V)
  apply (cancel_epi (evenClassProjection (generator n) (generator_generates n)
    (trivialCoefficientRep n V) d hd)).1
  rw [evenClassProjection_naturality]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (evenClassProjection (generator n) (generator_generates n)
    (trivialCoefficientRep n V) d hd).hom ((evenCoefficientCyclesMap (generator n) φ).hom x) = 0
  rw [evenClassProjection_eq_zero_iff, evenCoefficientCyclesMap_apply]
  refine ⟨x.val, ?_⟩
  change (coefficientNorm (trivialCoefficientRep n V)).hom x.val = ((n : ℕ) • 𝟙 V).hom x.val
  rw [trivialNorm_apply]
  simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]

/-- Actual positive-degree trivial cyclic cohomology is annihilated by the cyclic order. -/
lemma trivialCoefficient_scale_order_positive_zero (V : ModuleCat.{u} k) (d : ℕ) [NeZero d] :
    groupCohomology.map (MonoidHom.id (Group n))
      ((Rep.trivialFunctor k (Group n)).map ((n : ℕ) • 𝟙 V)) d = 0 := by
  rcases d.even_or_odd with hd | hd
  · exact trivialCoefficient_scale_order_even_zero n V d hd
  · exact trivialCoefficient_scale_order_odd_zero n V d hd

end Rep.FiniteCyclicGroup.PositiveOrder
