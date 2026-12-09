/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MenuSupportFunctions
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.NormNum

/-! Examples for `Domains.Economics.MenuSupportFunctions`: the support-functions theorem at
`Z = Fin 4` with the tangent vector `u = (1/2, 1/2, -1/2, -1/2)` and the singleton menus
`A = {p*}` and `B = {vertex 0}`, where `σ_A u = 0` and `σ_B u = 1/2`. Each conjunct of the
theorem is exercised: attainment and continuity on both menus, the mixture formula at
`lam = 1/2` (value `1/4`), the union formula (value `1/2`), singleton evaluation, the
uniform value `0`, and the `ε`-ball formula at `ε = 1/4` and `ε = 1/8`. A second instance
uses the non-singleton closed convex menu
`DomainsTest.Economics.MenuSupportFunctions.testBall`, the `1/4`-ball around `p*` with
support value `1/4`: its attainment and continuity, its `1/2`-mixture with `B` (value
`3/8`), and its union with `B` (value `1/2`). -/

@[expose] public section

namespace DomainsTest.Economics.MenuSupportFunctions

open MathlibExt.Economics.MenuSupportFunctionsWanted

/-- Test utility vector: `(1/2, 1/2, -1/2, -1/2)` on `Fin 4`. -/
private noncomputable def testU : Fin 4 → ℝ :=
  fun z => if z = 0 then 1 / 2 else if z = 1 then 1 / 2 else -1 / 2

/-- Test vertex lottery: mass `1` on outcome `0` of `Fin 4`. -/
private def testVertex : Fin 4 → ℝ := fun z => if z = 0 then 1 else 0

/-- `testU` lies on the tangent sphere: its coordinates sum to `0` and their squares
sum to `1`. -/
private theorem testU_mem : testU ∈ tangentSphere (Fin 4) := by
  refine ⟨?_, ?_⟩ <;> norm_num [testU, Fin.sum_univ_four]

/-- The uniform lottery on `Fin 4` is a lottery. -/
private theorem uniformLottery_fin4_mem :
    uniformLottery (Fin 4) ∈ lotterySimplex (Fin 4) := by
  refine ⟨fun z => one_div_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  have hunif : ∀ z : Fin 4, uniformLottery (Fin 4) z = 1 / (Fintype.card (Fin 4) : ℝ) :=
    fun z => rfl
  simp only [hunif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- `testVertex` is a lottery. -/
private theorem testVertex_mem : testVertex ∈ lotterySimplex (Fin 4) := by
  refine ⟨?_, ?_⟩
  · intro z
    simp only [testVertex]
    split <;> norm_num
  · norm_num [testVertex, Fin.sum_univ_four]

/-- The test type has at least two elements. -/
private theorem test_card : 2 ≤ Fintype.card (Fin 4) := by simp [Fintype.card_fin]

/-- The test mixture weight `1 / 2` lies in `[0, 1]`. -/
private theorem test_lam : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by
  refine ⟨?_, ?_⟩ <;> norm_num

/-- The uniform singleton is nonempty. -/
private theorem testA_nonempty : ({uniformLottery (Fin 4)} : Set (Fin 4 → ℝ)).Nonempty :=
  ⟨uniformLottery (Fin 4), rfl⟩

/-- The vertex singleton is nonempty. -/
private theorem testB_nonempty : ({testVertex} : Set (Fin 4 → ℝ)).Nonempty :=
  ⟨testVertex, rfl⟩

/-- The uniform singleton is closed. -/
private theorem testA_closed : IsClosed ({uniformLottery (Fin 4)} : Set (Fin 4 → ℝ)) :=
  isClosed_singleton

/-- The vertex singleton is closed. -/
private theorem testB_closed : IsClosed ({testVertex} : Set (Fin 4 → ℝ)) :=
  isClosed_singleton

/-- The uniform singleton sits in the simplex. -/
private theorem testA_sub : ({uniformLottery (Fin 4)} : Set (Fin 4 → ℝ))
    ⊆ lotterySimplex (Fin 4) := by
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst hp
  exact uniformLottery_fin4_mem

/-- The vertex singleton sits in the simplex. -/
private theorem testB_sub : ({testVertex} : Set (Fin 4 → ℝ))
    ⊆ lotterySimplex (Fin 4) := by
  intro p hp
  simp only [Set.mem_singleton_iff] at hp
  subst hp
  exact testVertex_mem

/-- Test non-singleton menu: the `1 / 4`-ball around the uniform lottery in the simplex. -/
private def testBall : Set (Fin 4 → ℝ) :=
  {p ∈ lotterySimplex (Fin 4) |
    Real.sqrt (∑ z, (p z - uniformLottery (Fin 4) z) ^ 2) ≤ 1 / 4}

/-- The test ball is nonempty: it contains the uniform lottery. -/
private theorem testBall_nonempty : testBall.Nonempty := by
  refine ⟨uniformLottery (Fin 4), uniformLottery_fin4_mem, ?_⟩
  have h0 : (∑ z : Fin 4, (uniformLottery (Fin 4) z - uniformLottery (Fin 4) z) ^ 2) = 0 := by
    simp
  rw [h0, Real.sqrt_zero]
  norm_num

/-- The test ball sits in the simplex. -/
private theorem testBall_sub : testBall ⊆ lotterySimplex (Fin 4) := fun _ hp => hp.1

/-- The test ball is closed: it is the intersection of the simplex with a sublevel set of a
continuous function. -/
private theorem testBall_closed : IsClosed testBall := by
  have hsimplex : IsClosed (lotterySimplex (Fin 4)) := by
    have hnonneg : IsClosed {p : Fin 4 → ℝ | ∀ z, 0 ≤ p z} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)
    have hsum : IsClosed {p : Fin 4 → ℝ | ∑ z, p z = 1} :=
      isClosed_eq (continuous_finsetSum _ fun z _ => continuous_apply z) continuous_const
    exact hnonneg.inter hsum
  have hball : IsClosed {p : Fin 4 → ℝ |
      Real.sqrt (∑ z, (p z - uniformLottery (Fin 4) z) ^ 2) ≤ 1 / 4} :=
    isClosed_le
      (Real.continuous_sqrt.comp
        (continuous_finsetSum _ fun z _ =>
          ((continuous_apply z).sub continuous_const).pow 2))
      continuous_const
  have heq : testBall = lotterySimplex (Fin 4) ∩ {p : Fin 4 → ℝ |
      Real.sqrt (∑ z, (p z - uniformLottery (Fin 4) z) ^ 2) ≤ 1 / 4} := by
    ext p
    rfl
  rw [heq]
  exact hsimplex.inter hball

/-- The test ball is convex: mixtures stay in the simplex coordinatewise, and the Euclidean
radius is convex by `(a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2` for `a + b = 1`. -/
private theorem testBall_convex : Convex ℝ testBall := by
  intro x hx y hy a b ha hb hab
  have hsq : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    intro u v
    have hnn : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = a * b * (u - v) ^ 2 - (a + b - 1) * (a * u ^ 2 + b * v ^ 2) := by ring
    have h0 : a + b - 1 = 0 := by linarith
    rw [h0, zero_mul, sub_zero] at hid
    linarith
  have hxc : x ∈ lotterySimplex (Fin 4) := hx.1
  have hyc : y ∈ lotterySimplex (Fin 4) := hy.1
  have hxE : Real.sqrt (∑ z, (x z - uniformLottery (Fin 4) z) ^ 2) ≤ 1 / 4 := hx.2
  have hyE : Real.sqrt (∑ z, (y z - uniformLottery (Fin 4) z) ^ 2) ≤ 1 / 4 := hy.2
  have hsumx : ∑ z, (x z - uniformLottery (Fin 4) z) ^ 2 ≤ (1 / 4) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (∑ z, (x z - uniformLottery (Fin 4) z) ^ 2) :=
      Real.sqrt_nonneg _
    have h := pow_le_pow_left₀ hnn hxE 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg (fun z _ => sq_nonneg _))] at h
  have hsumy : ∑ z, (y z - uniformLottery (Fin 4) z) ^ 2 ≤ (1 / 4) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (∑ z, (y z - uniformLottery (Fin 4) z) ^ 2) :=
      Real.sqrt_nonneg _
    have h := pow_le_pow_left₀ hnn hyE 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg (fun z _ => sq_nonneg _))] at h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z
    have hx0 : 0 ≤ x z := hxc.1 z
    have hy0 : 0 ≤ y z := hyc.1 z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hxc.2, hyc.2, mul_one, hab]
  · have hdecomp : ∀ z : Fin 4, ((a • x + b • y) z - uniformLottery (Fin 4) z)
        = a * (x z - uniformLottery (Fin 4) z) + b * (y z - uniformLottery (Fin 4) z) := by
      intro z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (uniformLottery (Fin 4) z) * hab
    have h1 : (∑ z : Fin 4, ((a • x + b • y) z - uniformLottery (Fin 4) z) ^ 2)
        ≤ ∑ z : Fin 4, (a * (x z - uniformLottery (Fin 4) z) ^ 2
          + b * (y z - uniformLottery (Fin 4) z) ^ 2) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hdecomp z]
      exact hsq _ _
    have h1' : (∑ z : Fin 4, (a * (x z - uniformLottery (Fin 4) z) ^ 2
        + b * (y z - uniformLottery (Fin 4) z) ^ 2))
        = a * (∑ z, (x z - uniformLottery (Fin 4) z) ^ 2)
          + b * (∑ z, (y z - uniformLottery (Fin 4) z) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have h2 : a * (∑ z, (x z - uniformLottery (Fin 4) z) ^ 2)
        + b * (∑ z, (y z - uniformLottery (Fin 4) z) ^ 2) ≤ (1 / 4) ^ 2 := by
      have e1 : a * (∑ z, (x z - uniformLottery (Fin 4) z) ^ 2) ≤ a * ((1 / 4) ^ 2) :=
        mul_le_mul_of_nonneg_left hsumx ha
      have e2 : b * (∑ z, (y z - uniformLottery (Fin 4) z) ^ 2) ≤ b * ((1 / 4) ^ 2) :=
        mul_le_mul_of_nonneg_left hsumy hb
      have e3 : a * ((1 / 4 : ℝ) ^ 2) + b * ((1 / 4 : ℝ) ^ 2) = ((1 / 4 : ℝ) ^ 2) := by
        have hfactor : a * ((1 / 4 : ℝ) ^ 2) + b * ((1 / 4 : ℝ) ^ 2)
            = (a + b) * ((1 / 4 : ℝ) ^ 2) := by ring
        rw [hfactor, hab, one_mul]
      calc a * (∑ z, (x z - uniformLottery (Fin 4) z) ^ 2)
            + b * (∑ z, (y z - uniformLottery (Fin 4) z) ^ 2)
          ≤ a * ((1 / 4) ^ 2) + b * ((1 / 4) ^ 2) := add_le_add e1 e2
        _ = (1 / 4) ^ 2 := e3
    have hsumle : (∑ z : Fin 4, ((a • x + b • y) z - uniformLottery (Fin 4) z) ^ 2)
        ≤ (1 / 4) ^ 2 := by
      calc (∑ z : Fin 4, ((a • x + b • y) z - uniformLottery (Fin 4) z) ^ 2)
          ≤ ∑ z : Fin 4, (a * (x z - uniformLottery (Fin 4) z) ^ 2
            + b * (y z - uniformLottery (Fin 4) z) ^ 2) := h1
        _ = a * (∑ z, (x z - uniformLottery (Fin 4) z) ^ 2)
            + b * (∑ z, (y z - uniformLottery (Fin 4) z) ^ 2) := h1'
        _ ≤ (1 / 4) ^ 2 := h2
    calc Real.sqrt (∑ z, ((a • x + b • y) z - uniformLottery (Fin 4) z) ^ 2)
        ≤ Real.sqrt ((1 / 4) ^ 2) := Real.sqrt_le_sqrt hsumle
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)

/-- The support-functions theorem instantiated at `Z = Fin 4` with the singleton test
menus `A = {p*}`, `B = {testVertex}`, weight `lam = 1 / 2` and vector `testU`. -/
private theorem test_main :
    (∃ a ∈ ({uniformLottery (Fin 4)} : Set (Fin 4 → ℝ)),
      supportFunction (Fin 4) {uniformLottery (Fin 4)} testU = ∑ z, testU z * a z) ∧
    (∃ b ∈ ({testVertex} : Set (Fin 4 → ℝ)),
      supportFunction (Fin 4) {testVertex} testU = ∑ z, testU z * b z) ∧
    ContinuousOn (supportFunction (Fin 4) {uniformLottery (Fin 4)})
      (tangentSphere (Fin 4)) ∧
    ContinuousOn (supportFunction (Fin 4) {testVertex}) (tangentSphere (Fin 4)) ∧
    (Convex ℝ ({uniformLottery (Fin 4)} : Set (Fin 4 → ℝ)) →
      Convex ℝ ({testVertex} : Set (Fin 4 → ℝ)) →
      supportFunction (Fin 4)
          (menuMixture (Fin 4) {uniformLottery (Fin 4)} {testVertex} (1 / 2)) testU =
        1 / 2 * supportFunction (Fin 4) {uniformLottery (Fin 4)} testU +
          (1 - 1 / 2) * supportFunction (Fin 4) {testVertex} testU) ∧
    (supportFunction (Fin 4) ({uniformLottery (Fin 4)} ∪ {testVertex}) testU =
      max (supportFunction (Fin 4) {uniformLottery (Fin 4)} testU)
        (supportFunction (Fin 4) {testVertex} testU)) ∧
    (∀ p ∈ lotterySimplex (Fin 4),
      supportFunction (Fin 4) {p} testU = ∑ z, testU z * p z) ∧
    (supportFunction (Fin 4) {uniformLottery (Fin 4)} testU = 0) ∧
    (∀ eps : ℝ, 0 ≤ eps → eps ≤ 1 / (Fintype.card (Fin 4) : ℝ) →
      supportFunction (Fin 4) {p ∈ lotterySimplex (Fin 4) |
        Real.sqrt (∑ z, (p z - uniformLottery (Fin 4) z) ^ 2) ≤ eps} testU = eps) :=
  menuSupportFunctions_mixture_union_singleton_ball (Fin 4) test_card
    {uniformLottery (Fin 4)} {testVertex} testA_nonempty testA_closed testA_sub
    testB_nonempty testB_closed testB_sub (1 / 2) test_lam testU testU_mem

/-- The support-functions theorem instantiated at `Z = Fin 4` with the non-singleton test
menu `A = testBall`, `B = {testVertex}`, weight `lam = 1 / 2` and vector `testU`. -/
private theorem test_main_ball :
    (∃ a ∈ testBall,
      supportFunction (Fin 4) testBall testU = ∑ z, testU z * a z) ∧
    (∃ b ∈ ({testVertex} : Set (Fin 4 → ℝ)),
      supportFunction (Fin 4) {testVertex} testU = ∑ z, testU z * b z) ∧
    ContinuousOn (supportFunction (Fin 4) testBall)
      (tangentSphere (Fin 4)) ∧
    ContinuousOn (supportFunction (Fin 4) {testVertex}) (tangentSphere (Fin 4)) ∧
    (Convex ℝ testBall →
      Convex ℝ ({testVertex} : Set (Fin 4 → ℝ)) →
      supportFunction (Fin 4)
          (menuMixture (Fin 4) testBall {testVertex} (1 / 2)) testU =
        1 / 2 * supportFunction (Fin 4) testBall testU +
          (1 - 1 / 2) * supportFunction (Fin 4) {testVertex} testU) ∧
    (supportFunction (Fin 4) (testBall ∪ {testVertex}) testU =
      max (supportFunction (Fin 4) testBall testU)
        (supportFunction (Fin 4) {testVertex} testU)) ∧
    (∀ p ∈ lotterySimplex (Fin 4),
      supportFunction (Fin 4) {p} testU = ∑ z, testU z * p z) ∧
    (supportFunction (Fin 4) {uniformLottery (Fin 4)} testU = 0) ∧
    (∀ eps : ℝ, 0 ≤ eps → eps ≤ 1 / (Fintype.card (Fin 4) : ℝ) →
      supportFunction (Fin 4) {p ∈ lotterySimplex (Fin 4) |
        Real.sqrt (∑ z, (p z - uniformLottery (Fin 4) z) ^ 2) ≤ eps} testU = eps) :=
  menuSupportFunctions_mixture_union_singleton_ball (Fin 4) test_card
    testBall {testVertex} testBall_nonempty testBall_closed testBall_sub
    testB_nonempty testB_closed testB_sub (1 / 2) test_lam testU testU_mem

/-- The maximum over the uniform singleton is attained. -/
example : ∃ a ∈ ({uniformLottery (Fin 4)} : Set (Fin 4 → ℝ)),
    supportFunction (Fin 4) {uniformLottery (Fin 4)} testU
      = ∑ z, testU z * a z := by
  obtain ⟨hAttA, -, -, -, -, -, -, -, -⟩ := test_main
  exact hAttA

/-- The maximum over the vertex singleton is attained. -/
example : ∃ b ∈ ({testVertex} : Set (Fin 4 → ℝ)),
    supportFunction (Fin 4) {testVertex} testU = ∑ z, testU z * b z := by
  obtain ⟨-, hAttB, -, -, -, -, -, -, -⟩ := test_main
  exact hAttB

/-- The support function over the uniform singleton is continuous on the tangent sphere. -/
example : ContinuousOn (supportFunction (Fin 4) {uniformLottery (Fin 4)})
    (tangentSphere (Fin 4)) := by
  obtain ⟨-, -, hContA, -, -, -, -, -, -⟩ := test_main
  exact hContA

/-- The support function over the vertex singleton is continuous on the tangent sphere. -/
example : ContinuousOn (supportFunction (Fin 4) {testVertex})
    (tangentSphere (Fin 4)) := by
  obtain ⟨-, -, -, hContB, -, -, -, -, -⟩ := test_main
  exact hContB

/-- The vertex singleton evaluates the dot product: `σ_B u = u 0 = 1 / 2`. -/
example : supportFunction (Fin 4) {testVertex} testU = 1 / 2 := by
  obtain ⟨-, -, -, -, -, -, hSing, -, -⟩ := test_main
  have h := hSing testVertex testVertex_mem
  rw [h]
  norm_num [testU, testVertex, Fin.sum_univ_four]

/-- The uniform singleton has support value `0`. -/
example : supportFunction (Fin 4) {uniformLottery (Fin 4)} testU = 0 := by
  obtain ⟨-, -, -, -, -, -, -, hUnif, -⟩ := test_main
  exact hUnif

/-- The `1 / 2`-mixture of the test singletons has support value `1 / 4`. -/
example : supportFunction (Fin 4)
    (menuMixture (Fin 4) {uniformLottery (Fin 4)} {testVertex} (1 / 2)) testU
    = 1 / 4 := by
  obtain ⟨-, -, -, -, hMix, -, hSing, hUnif, -⟩ := test_main
  have h := hMix (convex_singleton _) (convex_singleton _)
  have hB : supportFunction (Fin 4) {testVertex} testU = 1 / 2 := by
    have hh := hSing testVertex testVertex_mem
    rw [hh]
    norm_num [testU, testVertex, Fin.sum_univ_four]
  rw [h, hUnif, hB]
  norm_num

/-- The union of the test singletons has support value `max 0 (1 / 2) = 1 / 2`. -/
example : supportFunction (Fin 4)
    ({uniformLottery (Fin 4)} ∪ {testVertex}) testU = 1 / 2 := by
  obtain ⟨-, -, -, -, -, hUnion, hSing, hUnif, -⟩ := test_main
  have hB : supportFunction (Fin 4) {testVertex} testU = 1 / 2 := by
    have hh := hSing testVertex testVertex_mem
    rw [hh]
    norm_num [testU, testVertex, Fin.sum_univ_four]
  rw [hUnion, hUnif, hB]
  norm_num

/-- The `1 / 4`-ball around `p*` (the largest radius the theorem covers) has constant
support value `1 / 4`. -/
example : supportFunction (Fin 4) {p ∈ lotterySimplex (Fin 4) |
    Real.sqrt (∑ z, (p z - uniformLottery (Fin 4) z) ^ 2) ≤ 1 / 4} testU
    = 1 / 4 := by
  obtain ⟨-, -, -, -, -, -, -, -, hBall⟩ := test_main
  refine hBall (1 / 4) (by norm_num) ?_
  rw [Fintype.card_fin]
  norm_num

/-- The `1 / 8`-ball around `p*` has constant support value `1 / 8`. -/
example : supportFunction (Fin 4) {p ∈ lotterySimplex (Fin 4) |
    Real.sqrt (∑ z, (p z - uniformLottery (Fin 4) z) ^ 2) ≤ 1 / 8} testU
    = 1 / 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, hBall⟩ := test_main
  refine hBall (1 / 8) (by norm_num) ?_
  rw [Fintype.card_fin]
  norm_num

/-- At weight `0` the mixture support function equals the support function of `B`. -/
example : supportFunction (Fin 4)
    (menuMixture (Fin 4) {uniformLottery (Fin 4)} {testVertex} 0) testU
    = supportFunction (Fin 4) {testVertex} testU := by
  have hlam0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_refl _, zero_le_one⟩
  have h := menuSupportFunctions_mixture_union_singleton_ball (Fin 4) test_card
    {uniformLottery (Fin 4)} {testVertex} testA_nonempty testA_closed testA_sub
    testB_nonempty testB_closed testB_sub 0 hlam0 testU testU_mem
  obtain ⟨-, -, -, -, hMix, -, -, -, -⟩ := h
  have h0 := hMix (convex_singleton _) (convex_singleton _)
  rw [h0]
  norm_num

/-- The test ball has support value `1 / 4`. -/
example : supportFunction (Fin 4) testBall testU = 1 / 4 := by
  obtain ⟨-, -, -, -, -, -, -, -, hBall⟩ := test_main_ball
  exact hBall (1 / 4) (by norm_num) (by rw [Fintype.card_fin]; norm_num)

/-- The maximum over the non-singleton test ball is attained. -/
example : ∃ a ∈ testBall,
    supportFunction (Fin 4) testBall testU = ∑ z, testU z * a z := by
  obtain ⟨hAttC, -, -, -, -, -, -, -, -⟩ := test_main_ball
  exact hAttC

/-- The support function over the test ball is continuous on the tangent sphere. -/
example : ContinuousOn (supportFunction (Fin 4) testBall)
    (tangentSphere (Fin 4)) := by
  obtain ⟨-, -, hContC, -, -, -, -, -, -⟩ := test_main_ball
  exact hContC

/-- The `1 / 2`-mixture of the test ball with the vertex singleton has support value `3 / 8`:
half of `1 / 4` plus half of `1 / 2`. -/
example : supportFunction (Fin 4)
    (menuMixture (Fin 4) testBall {testVertex} (1 / 2)) testU
    = 3 / 8 := by
  obtain ⟨-, -, -, -, hMix, -, hSing, -, hBall⟩ := test_main_ball
  have h := hMix testBall_convex (convex_singleton _)
  have hC : supportFunction (Fin 4) testBall testU = 1 / 4 :=
    hBall (1 / 4) (by norm_num) (by rw [Fintype.card_fin]; norm_num)
  have hB : supportFunction (Fin 4) {testVertex} testU = 1 / 2 := by
    have hh := hSing testVertex testVertex_mem
    rw [hh]
    norm_num [testU, testVertex, Fin.sum_univ_four]
  rw [h, hC, hB]
  norm_num

/-- The union of the test ball with the vertex singleton has support value
`max (1 / 4) (1 / 2) = 1 / 2`. -/
example : supportFunction (Fin 4)
    (testBall ∪ {testVertex}) testU = 1 / 2 := by
  obtain ⟨-, -, -, -, -, hUnion, hSing, -, hBall⟩ := test_main_ball
  have hC : supportFunction (Fin 4) testBall testU = 1 / 4 :=
    hBall (1 / 4) (by norm_num) (by rw [Fintype.card_fin]; norm_num)
  have hB : supportFunction (Fin 4) {testVertex} testU = 1 / 2 := by
    have hh := hSing testVertex testVertex_mem
    rw [hh]
    norm_num [testU, testVertex, Fin.sum_univ_four]
  rw [hUnion, hC, hB]
  norm_num

end DomainsTest.Economics.MenuSupportFunctions
