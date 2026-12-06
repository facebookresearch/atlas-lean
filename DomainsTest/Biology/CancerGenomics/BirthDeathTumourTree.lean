/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BirthDeathTumourTree

/-! Tests for the cell tree of a birth–death tumour, on the noise `ω₀` in which every cell lives
`τ = ln 2 / (b + d)`, divides when `b > 0`, and receives one new mutation: at time `0` exactly the
`N₀` founders are alive, so the spectrum of preexisting mutations is the initial spectrum; and on
`[τ, 2τ)` exactly the `2 N₀` daughters are alive, each carrying its one new mutation, so the
burden of new mutations is `2 N₀`. The noise law is a probability measure. -/

public section

open MeasureTheory ProbabilityTheory Domains.Biology.CancerGenomics.BirthDeathTumourTree
open scoped unitInterval NNReal

namespace DomainsTest.Biology.CancerGenomics.BirthDeathTumourTree

example (m : ℝ≥0) : IsProbabilityMeasure (noiseLaw m) := inferInstance

/-- The noise in which every potential cell has clock coordinate `1/2`, division coordinate `0`
and one new mutation. -/
noncomputable def ω₀ : Noise := fun _ ↦ (⟨1 / 2, by norm_num, by norm_num⟩, 0, 1)

theorem lifetime_ω₀ (b d : ℝ) (c : Cell) : lifetime b d ω₀ c = Real.log 2 / (b + d) := by
  simp [lifetime, ω₀, Real.log_inv]

theorem birthTime_ω₀ (b d : ℝ) (i : ℕ) (p : List Bool) :
    birthTime b d ω₀ i p = p.length * (Real.log 2 / (b + d)) := by
  induction p with
  | nil => simp [birthTime]
  | cons x p ih =>
    simp only [birthTime, ih, lifetime_ω₀, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem isBorn_ω₀ {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (N₀ i : ℕ) (p : List Bool) :
    IsBorn N₀ b d ω₀ i p ↔ i < N₀ := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have h : (0 : ℝ) < b / (b + d) := by positivity
    simp [IsBorn, ih, Divides, ω₀, h]

/-- The cells alive at time `0` are the founders. -/
theorem alive_zero {b d : ℝ} (hbd : 0 < b + d) (N₀ : ℕ) :
    {c | IsAlive N₀ b d ω₀ 0 c} =
      ((Finset.range N₀).image fun i ↦ ((i, []) : Cell) : Set Cell) := by
  have hτ : 0 < Real.log 2 / (b + d) := div_pos (Real.log_pos one_lt_two) hbd
  ext ⟨i, p⟩
  simp only [Set.mem_ofPred_eq, IsAlive, BornBy, birthTime_ω₀, lifetime_ω₀, Finset.coe_image,
    Finset.coe_range, Set.mem_image, Set.mem_Iio, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hborn, hle⟩, -⟩
    rcases p with _ | ⟨x, p⟩
    · exact ⟨i, hborn, rfl, rfl⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hle
      nlinarith [(Nat.cast_nonneg p.length : (0 : ℝ) ≤ p.length)]
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨⟨hj, by simp⟩, by simpa using hτ⟩

-- At time `0` the population is the `N₀` founders.
example {b d : ℝ} (hbd : 0 < b + d) (N₀ : ℕ) : popSize N₀ b d 0 ω₀ = N₀ := by
  rw [popSize, alive_zero hbd, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ fun a a' h ↦ by simpa using h, Finset.card_range]

-- At time `0` a preexisting mutation is carried by its founders, so the spectrum of
-- preexisting mutations is the initial spectrum.
example {b d : ℝ} (hbd : 0 < b + d) {N₀ : ℕ} {ι : Type*} [Fintype ι]
    (carriers : ι → Finset (Fin N₀)) (k : ℕ) :
    sfsPreCount b d 0 carriers k ω₀ = initialSFS carriers k := by
  have hclone (C : Finset (Fin N₀)) : cloneSize N₀ b d 0 C ω₀ = C.card := by
    have hset : {c | IsAlive N₀ b d ω₀ 0 c ∧ ∃ i ∈ C, (i : ℕ) = c.1} =
        ((C.image fun i : Fin N₀ ↦ (((i : ℕ), []) : Cell)) : Set Cell) := by
      ext ⟨j, p⟩
      have h := Set.ext_iff.1 (alive_zero hbd N₀) (j, p)
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
        Set.mem_Iio, Prod.mk.injEq] at h ⊢
      rw [h]
      constructor
      · rintro ⟨⟨_, -, rfl, rfl⟩, i, hi, rfl⟩
        exact ⟨i, hi, rfl, rfl⟩
      · rintro ⟨i, hi, rfl, rfl⟩
        exact ⟨⟨i, i.2, rfl, rfl⟩, i, hi, rfl⟩
    rw [cloneSize, hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ fun a a' h ↦
      Fin.ext (by simpa using h)]
  simp only [sfsPreCount, initialSFS, hclone]

/-- The daughters of the founders. -/
noncomputable def daughters (N₀ : ℕ) : Finset Cell :=
  (Finset.range N₀ ×ˢ (Finset.univ : Finset Bool)).image fun ix ↦ ((ix.1, [ix.2]) : Cell)

theorem card_daughters (N₀ : ℕ) : (daughters N₀).card = 2 * N₀ := by
  rw [daughters, Finset.card_image_of_injective _ fun a a' h ↦ by
      simp only [Prod.mk.injEq, List.cons.injEq, and_true] at h
      exact Prod.ext h.1 h.2,
    Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- On `[τ, 2τ)` a cell is born by time `t` exactly when it is a founder or a founder's
daughter, and alive exactly when it is a daughter. -/
theorem bornBy_alive_one {b d t : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (N₀ : ℕ)
    (ht₁ : Real.log 2 / (b + d) ≤ t) (ht₂ : t < 2 * (Real.log 2 / (b + d))) (c : Cell) :
    (c.2 ≠ [] ∧ BornBy N₀ b d ω₀ t c ↔ c ∈ daughters N₀) ∧
      (IsAlive N₀ b d ω₀ t c ↔ c ∈ daughters N₀) := by
  obtain ⟨i, p⟩ := c
  have hτ : 0 < Real.log 2 / (b + d) := div_pos (Real.log_pos one_lt_two) (by linarith)
  have hmem : (i, p) ∈ daughters N₀ ↔ i < N₀ ∧ p.length = 1 := by
    simp only [daughters, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, and_true, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨j, x, hj, rfl, rfl⟩
      exact ⟨hj, rfl⟩
    · rintro ⟨hi, hp⟩
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hp
      exact ⟨i, x, hi, rfl, rfl⟩
  simp only [ne_eq, IsAlive, BornBy, isBorn_ω₀ hb hd, birthTime_ω₀, lifetime_ω₀, hmem]
  have hlen (n : ℕ) (h : (n : ℝ) * (Real.log 2 / (b + d)) ≤ t) : n ≤ 1 := by
    by_contra hn
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith
  refine ⟨⟨fun ⟨hp, hi, hle⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hp⟩ ↦ ⟨?_, hi, ?_⟩⟩,
    ⟨fun ⟨⟨hi, hle⟩, hlt⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hp⟩ ↦ ⟨⟨hi, ?_⟩, ?_⟩⟩⟩
  · have := hlen _ hle
    have : p.length ≠ 0 := fun h ↦ hp (List.length_eq_zero_iff.1 h)
    omega
  · rintro rfl
    simp at hp
  · rw [hp]
    simpa using ht₁
  · have h1 := hlen _ hle
    have h0 : p.length ≠ 0 := by
      intro h
      rw [h] at hlt
      simp only [Nat.cast_zero, zero_mul, zero_add] at hlt
      linarith
    omega
  · rw [hp]
    simpa using ht₁
  · rw [hp]
    linarith

-- On `[τ, 2τ)`, with `b > 0`, the population is the `2 N₀` daughters, and each carries its one
-- new mutation: `Z(t) = 2 N₀` and `B^{(new)}(t) = 2 N₀`.
example {b d t : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (N₀ : ℕ) (ht₁ : Real.log 2 / (b + d) ≤ t)
    (ht₂ : t < 2 * (Real.log 2 / (b + d))) :
    popSize N₀ b d t ω₀ = 2 * N₀ ∧ burdenNewCount N₀ b d t ω₀ = 2 * N₀ := by
  have hb' := bornBy_alive_one hb hd N₀ ht₁ ht₂
  have halive : {c | IsAlive N₀ b d ω₀ t c} = (daughters N₀ : Set Cell) := by
    ext c
    exact (hb' c).2
  have hnodes : livingNodes N₀ b d t ω₀ = (daughters N₀ : Set Cell) := by
    ext c
    simp only [livingNodes, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨fun h ↦ (hb' c).1.1 ⟨h.1, h.2.1⟩, fun h ↦ ⟨((hb' c).1.2 h).1, ((hb' c).1.2 h).2, ?_⟩⟩
    have hfin : {c' | IsAlive N₀ b d ω₀ t c' ∧ IsDescendant c c'}.Finite :=
      (daughters N₀).finite_toSet.subset fun c' hc' ↦ (hb' c').2.1 hc'.1
    exact Nat.one_le_iff_ne_zero.2 (Set.ncard_pos hfin |>.2
      ⟨c, (hb' c).2.2 h, rfl, List.suffix_refl _⟩).ne'
  refine ⟨by rw [popSize, halive, Set.ncard_coe_finset, card_daughters], ?_⟩
  rw [burdenNewCount, hnodes, finsum_mem_coe_finset]
  simp [newMutations, ω₀, card_daughters]

end DomainsTest.Biology.CancerGenomics.BirthDeathTumourTree
