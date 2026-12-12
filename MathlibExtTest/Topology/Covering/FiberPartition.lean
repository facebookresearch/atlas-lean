/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.FiberPartition
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

noncomputable section
open Set Function CoverPartition
namespace FiberPartitionTest

private instance : LocallyPathConnectedSpace UnitAddCircle :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.locallyPathConnectedSpace
private def power (n : ℕ) (z : UnitAddCircle) := n • z
private theorem cov (n : ℕ) [NeZero n] : IsCoveringMap (power n) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).isCoveringMap
private theorem onto (n : ℕ) [NeZero n] : Surjective (power n) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).surjective
private def factor (m n : ℕ) [NeZero m] [NeZero n] (h : m * n = 6) :
    Tower (power 6) UnitAddCircle where
  upper := ⟨power n, (cov n).continuous⟩
  onto := onto n
  lower := power m
  covering := cov m
  triangle := funext fun z ↦ by change m • n • z = 6 • z; rw [← mul_nsmul, Nat.mul_comm n m, h]
private abbrev byTwo := factor 3 2 (by decide)
private abbrev byThree := factor 2 3 (by decide)
private abbrev R₂ := byTwo.partition (cov 6) 0
private abbrev R₃ := byThree.partition (cov 6) 0
private def turn (i : ZMod 6) : power 6 ⁻¹' {0} :=
  ⟨ZMod.toAddCircle i, by
    change 6 • ZMod.toAddCircle i = 0; rw [← map_nsmul, nsmul_eq_mul]
    change ZMod.toAddCircle ((6 : ZMod 6) * i) = 0
    rw [show (6 : ZMod 6) = 0 by decide, zero_mul, map_zero]⟩
private theorem two (i j : ZMod 6) : R₂.r (turn i) (turn j) ↔ 2 * i = 2 * j := by
  rw [Tower.partition_rel]; change 2 • ZMod.toAddCircle i = 2 • ZMod.toAddCircle j ↔ _
  rw [← map_nsmul, ← map_nsmul, (ZMod.toAddCircle_injective 6).eq_iff]; simp [nsmul_eq_mul]
private theorem three (i j : ZMod 6) : R₃.r (turn i) (turn j) ↔ 3 * i = 3 * j := by
  rw [Tower.partition_rel]; change 3 • ZMod.toAddCircle i = 3 • ZMod.toAddCircle j ↔ _
  rw [← map_nsmul, ← map_nsmul, (ZMod.toAddCircle_injective 6).eq_iff]; simp [nsmul_eq_mul]

-- These two middle circles are homeomorphic, but neither factors through the other over both ends.
example : ¬ (∃ k, Tower.Compares byTwo byThree k) ∧ ¬ (∃ l, Tower.Compares byThree byTwo l) := by
  constructor
  · rintro ⟨k, hk⟩
    have h := hk.refines byTwo byThree (cov 6) 0
    exact (by decide : ¬ (3 * (0 : ZMod 6) = 3 * 3))
      ((three 0 3).mp (h ((two 0 3).mpr (by decide))))
  · rintro ⟨l, hl⟩
    have h := hl.refines byThree byTwo (cov 6) 0
    exact (by decide : ¬ (2 * (0 : ZMod 6) = 2 * 2))
      ((two 0 2).mp (h ((three 0 2).mpr (by decide))))

example : ∃! e : Space R₂ ≃ₜ UnitAddCircle,
    e ∘ down R₂ = power 2 ∧ power 3 ∘ e = proj R₂ := model_unique R₂ byTwo rfl

-- Merge two double covers with a half-turn offset in the second copy.
private abbrev sumMap (z : Bool × UnitAddCircle) := power 2 z.2
private lemma sum_cov : IsCoveringMap sumMap :=
  ((IsCoveringMap.of_discreteTopology (f := fun _ : Bool ↦ ())).prodMap (cov 2)).homeomorph_comp
    (Homeomorph.uniqueProd Unit UnitAddCircle)
private def half : UnitAddCircle := ZMod.toAddCircle (1 : ZMod 2)
private lemma twice : 2 • half = 0 := by
  change 2 • ZMod.toAddCircle (1 : ZMod 2) = 0; rw [← map_nsmul]
  rw [show 2 • (1 : ZMod 2) = 0 by decide, map_zero]
private lemma half_ne : half ≠ 0 := fun e ↦ (by decide : (1 : ZMod 2) ≠ 0)
  (ZMod.toAddCircle_injective 2 (e.trans (map_zero _).symm))
private def offset : Tower sumMap UnitAddCircle where
  upper := ⟨fun z ↦ if z.1 then z.2 + half else z.2, continuous_prod_of_discrete_left.mpr
    (by intro b; cases b <;> simp <;> fun_prop)⟩
  onto z := ⟨(false, z), rfl⟩
  lower := power 2
  covering := cov 2
  triangle := by
    funext ⟨b, z⟩; cases b
    · rfl
    · change 2 • (z + half) = 2 • z; rw [nsmul_add, twice, add_zero]
private abbrev cross := offset.partition sum_cov 0
private def a : sumMap ⁻¹' {0} := ⟨(false, half), twice⟩
private def b : sumMap ⁻¹' {0} := ⟨(true, 0), by change 2 • (0 : UnitAddCircle) = 0; simp⟩
private def c : sumMap ⁻¹' {0} := ⟨(false, 0), by change 2 • (0 : UnitAddCircle) = 0; simp⟩

example : down cross a.val = down cross b.val ∧ down cross c.val ≠ down cross b.val := by
  constructor
  · apply (fiber_eq cross a b).mpr; rw [Tower.partition_rel]
    change half = 0 + half; simp
  · intro eq; have h := (Tower.partition_rel offset sum_cov 0 c b).mp ((fiber_eq cross c b).mp eq)
    change (0 : UnitAddCircle) = 0 + half at h; exact half_ne (by simpa using h.symm)

example : ∃! e : Space cross ≃ₜ UnitAddCircle,
    e ∘ down cross = offset.upper ∧ power 2 ∘ e = proj cross := model_unique cross offset rfl

private lemma fiber_card (n : ℕ) [NeZero n] : Nat.card (power n ⁻¹' {0}) = n := by
  let f (i : ZMod n) : power n ⁻¹' {0} := ⟨ZMod.toAddCircle i, by
    change n • ZMod.toAddCircle i = 0; rw [← map_nsmul]; simp [nsmul_eq_mul]⟩
  have bij : Bijective f := by
    refine ⟨fun _ _ h ↦ ZMod.toAddCircle_injective n (congrArg Subtype.val h), ?_⟩
    rintro ⟨z, hz⟩; obtain ⟨j, _, hj⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp hz
    refine ⟨j, Subtype.ext ?_⟩; change ZMod.toAddCircle (j : ZMod n) = z
    rw [ZMod.toAddCircle_natCast]; simpa only [mul_one] using hj
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_zmod n)

example : NoProper (power 3) :=
  prime_sheets (cov 3) (onto 3) 0 (by rw [fiber_card]; decide)


-- A partition into a pair and a singleton on the triple fiber is not invariant.
private def third (i : ZMod 3) : power 3 ⁻¹' {0} := ⟨ZMod.toAddCircle i, by
  change 3 • ZMod.toAddCircle i = 0; rw [← map_nsmul]
  have h : 3 • i = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [h, map_zero]⟩
private abbrev uneven := Setoid.ker (fun a : power 3 ⁻¹' {0} ↦ a.val = 0)
private lemma third_zero (i : ZMod 3) : (third i).val = 0 ↔ i = 0 := by
  change ZMod.toAddCircle i = 0 ↔ i = 0
  exact ⟨fun h ↦ ZMod.toAddCircle_injective 3 (h.trans (map_zero _).symm),
    fun h ↦ h ▸ map_zero _⟩

example : ¬ ∀ (γ : Path.Homotopic.Quotient (0 : UnitAddCircle) 0) {a b}, uneven.r a b →
    uneven.r ((cov 3).monodromy γ a) ((cov 3).monodromy γ b) := by
  intro h
  obtain ⟨Y, _, T, ht⟩ := (realization_iff (cov 3) 0 uneven).mpr h
  have h₁₂ : uneven.r (third 1) (third 2) := by
    apply propext; change (third 1).val = 0 ↔ (third 2).val = 0
    rw [third_zero, third_zero]; decide
  have h₀₁ : ¬ uneven.r (third 0) (third 1) := by
    change ¬ (((third 0).val = 0) = ((third 1).val = 0)); rw [third_zero, third_zero]; decide
  have nat3 : (Nat.card (power 3 ⁻¹' {0})).Prime := by rw [fiber_card]; decide
  rcases prime_sheets (cov 3) (onto 3) 0 nat3 Y T with hu | hl
  · have rel : (T.partition (cov 3) 0).r (third 1) (third 2) := by
      rw [ht]; exact h₁₂
    have eq := hu.bijective.injective ((Tower.partition_rel T (cov 3) 0 _ _).mp rel)
    exact (by decide : (1 : ZMod 3) ≠ 2) (ZMod.toAddCircle_injective 3 eq)
  · have eq (a : power 3 ⁻¹' {0}) : T.lower (T.upper a.val) = 0 :=
      (congrFun T.triangle _).trans a.property
    apply h₀₁; rw [← ht]
    apply (Tower.partition_rel T (cov 3) 0 _ _).mpr
    exact hl.bijective.injective ((eq _).trans (eq _).symm)

end FiberPartitionTest
