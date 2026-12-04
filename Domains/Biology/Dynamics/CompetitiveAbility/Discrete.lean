/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PopulationContest
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The discrete competitive-ability game

In the game of Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, each of `n` species
of asexually reproducing microbes is a distribution of individual competitive abilities. In
the discrete model the possible abilities are `x_j = j / M` for `j = 0, …, M`, and a species'
strategy is a map `B` with values `B j ≥ 0` at the `x_j`, abundance `|B| = ∑ j, B j > 0` and
mean competitive ability `MCA(B) = (∑ j, x_j B j) / |B| ≤ 1 / 2` (Definition 1). In an encounter
the more able individual wins and equal abilities draw, and the payoff of species `k` against
the profile `A` is Eq (3),

`℘(A_k; A_{-k}) = (∑ ℓ, |A ℓ|)⁻¹ * ∑ j, A k j * (∑ i < j, ∑ ℓ, A ℓ i - ∑ i > j, ∑ ℓ, A ℓ i)`.

The game is a `MathlibExt.GameTheory.PopulationContest`, with the abundance as mass and the
advantage `∑ j, B j * (∑ i < j, O i - ∑ i > j, O i)` as an alternating bilinear form, so that, for
`n ≥ 2` species, its Nash equilibria and its equilibrium strategies (Definition 3) are described
by the strategies that no strategy beats.

## Main definitions

* `ability M j`: the competitive ability `x_j = j / M`.
* `abundance B` and `mca B`: the abundance `|B|` and the mean competitive ability `MCA(B)`.
* `IsStrategy B`: `B` is a strategy (Definition 1); `strategies M` is the set of strategies.
* `payoff A k`: the payoff Eq (3) of species `k` at the profile `A`.
* `game M n`: the game of `n` species as a `StrategicGame`, so that `StrategicGame.IsNash` is the
  source's equilibrium point (Definition 3).
* `IsEquilibriumStrategy M n B`: `B` is the strategy of some species in some equilibrium point
  of `game M n` (Definition 3).

The characterizations of the equilibrium strategies and equilibrium points are stated in
`Domains.Biology.Dynamics.CompetitiveAbility.EquilibriumStrategies`.

## References

* S. Menden-Deuer, J. Rowlett, M. Nursultanov, S. Collins and T. Rynearson, "Biodiversity of
  marine microbes is safeguarded by phenotypic heterogeneity in ecological traits", PLoS ONE
  16(8) (2021) e0254799, Definitions 1 and 3, Eqs (1) and (3), Theorem 1 and its proof in the
  S1 Appendix, <https://doi.org/10.1371/journal.pone.0254799>.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.CompetitiveAbility.Discrete

open Finset MathlibExt.GameTheory

variable {M : ℕ}

-- The competitive ability `x_j = j / M` of index `j = 0, …, M` (with `x / 0 = 0`, so `x_0 = 0`
-- when `M = 0`).
noncomputable def ability (M : ℕ) (j : Fin (M + 1)) : ℝ := (j : ℝ) / M

-- The abundance `|B| = ∑ j, B j` of a map `B` giving the weight `B j` of each ability `x_j`.
def abundance (B : Fin (M + 1) → ℝ) : ℝ := ∑ j, B j

/-- **Mean competitive ability in the discrete competitive-ability game.** The mean competitive
ability `MCA(B) = (∑ j, x_j B j) / ∑ j, B j` of a map `B` giving the weight `B j` of each
ability `x_j = j / M`, `j = 0, …, M` (with `x / 0 = 0`, so `x_0 = 0` when `M = 0`).

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definition 1, Eq (1). -/
noncomputable def mca (B : Fin (M + 1) → ℝ) : ℝ := (∑ j, ability M j * B j) / abundance B

/-- **Strategy of the discrete competitive-ability game.** A map `B` giving the weight `B j` of each
ability `x_j = j / M`, `j = 0, …, M`, is a strategy when `B j ≥ 0` for every `j`, its abundance
`∑ j, B j` is positive, and its mean competitive ability `(∑ j, x_j B j) / ∑ j, B j` is at most
`1 / 2` (with `x / 0 = 0`, so `x_0 = 0` when `M = 0`).

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definition 1, Eq (1). -/
def IsStrategy (B : Fin (M + 1) → ℝ) : Prop :=
  (∀ j, 0 ≤ B j) ∧ 0 < abundance B ∧ mca B ≤ 1 / 2

-- The set of strategies.
def strategies (M : ℕ) : Set (Fin (M + 1) → ℝ) := {B | IsStrategy B}

/-- **Payoff in the discrete competitive-ability game.** The payoff of species `k` at the profile
`A`, where `A ℓ j` is the weight of ability `x_j` in species `ℓ`:
`(∑ ℓ, |A ℓ|)⁻¹ * ∑ j, A k j * (∑ i < j, ∑ ℓ, A ℓ i - ∑ i > j, ∑ ℓ, A ℓ i)`, with
`|A ℓ| = ∑ j, A ℓ j` and `x⁻¹ = 0` for `x = 0`. For nonnegative weights it counts the encounters
that species `k` wins minus those it loses, against all individuals including its own, divided
by the total abundance.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Eq (3). -/
noncomputable def payoff {n : ℕ} (A : Fin n → Fin (M + 1) → ℝ) (k : Fin n) : ℝ :=
  (∑ ℓ, abundance (A ℓ))⁻¹ *
    ∑ j, A k j * (∑ i ∈ Iio j, ∑ ℓ, A ℓ i - ∑ i ∈ Ioi j, ∑ ℓ, A ℓ i)

/-! ### Linear structure -/

-- The advantage of `B` over `O`: for nonnegative weights, the number of encounters that `B`
-- wins against `O` minus the number it loses.
def adv (B O : Fin (M + 1) → ℝ) : ℝ := ∑ j, B j * (∑ i ∈ Iio j, O i - ∑ i ∈ Ioi j, O i)

-- The tilt `∑ j, B j * (2 j - M)`, which is `2 M (∑ j, x_j B j - |B| / 2)`.
def tilt (B : Fin (M + 1) → ℝ) : ℝ := ∑ j, B j * (2 * (j : ℝ) - M)

-- The abundance as a linear map.
def abundanceₗ (M : ℕ) : (Fin (M + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun := abundance
  map_add' B C := by simp [abundance, sum_add_distrib]
  map_smul' c B := by simp [abundance, mul_sum]

-- The advantage as a bilinear map.
def advₗ (M : ℕ) : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ adv
    (fun B C O ↦ by simp only [adv, Pi.add_apply, add_mul, sum_add_distrib])
    (fun c B O ↦ by simp only [adv, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc])
    (fun B O P ↦ by
      simp only [adv, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.add_apply, sum_add_distrib]
      ring)
    (fun c B O ↦ by
      simp only [adv, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      ring)

-- The tilt as a linear map.
def tiltₗ (M : ℕ) : (Fin (M + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun := tilt
  map_add' B C := by simp [tilt, add_mul, sum_add_distrib]
  map_smul' c B := by simp [tilt, mul_sum, mul_assoc]

lemma advₗ_apply (B O : Fin (M + 1) → ℝ) : advₗ M B O = adv B O := rfl

lemma abundanceₗ_apply (B : Fin (M + 1) → ℝ) : abundanceₗ M B = abundance B := rfl

lemma tiltₗ_apply (B : Fin (M + 1) → ℝ) : tiltₗ M B = tilt B := rfl

-- Competition within a population cancels.
lemma adv_self (B : Fin (M + 1) → ℝ) : adv B B = 0 := by
  unfold adv
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  rw [sub_eq_zero, sum_comm' (t' := univ) (s' := fun i ↦ Ioi i)]
  · exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ mul_comm _ _
  · intro j i
    simp

lemma advₗ_self (B : Fin (M + 1) → ℝ) : advₗ M B B = 0 := adv_self B

-- The advantage is antisymmetric.
lemma adv_swap (B O : Fin (M + 1) → ℝ) : adv B O = -adv O B :=
  PopulationContest.adv_swap (adv := advₗ M) advₗ_self B O

/-! ### Constant maps -/

lemma sum_two_mul_sub (M : ℕ) : ∑ j : Fin (M + 1), (2 * (j : ℝ) - M) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ 2 * (j : ℝ) - M) (M + 1), sum_sub_distrib, ← mul_sum,
    sum_const, card_range]
  have h := sum_range_id_mul_two (M + 1)
  rw [Nat.add_sub_cancel] at h
  have h' : (∑ i ∈ range (M + 1), (i : ℝ)) * 2 = (M + 1) * M := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast at this
    exact this
  rw [nsmul_eq_mul]
  push_cast
  linarith

-- The advantage over a constant map is proportional to the tilt.
lemma adv_const (B : Fin (M + 1) → ℝ) (c : ℝ) : adv B (fun _ ↦ c) = c * tilt B := by
  unfold adv tilt
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [sum_const, Fin.card_Iio, Fin.card_Ioi, nsmul_eq_mul]
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.mp j.isLt
  rw [show M + 1 - 1 - (j : ℕ) = M - j by omega, Nat.cast_sub hj]
  ring

lemma tilt_const (c : ℝ) : tilt (fun _ : Fin (M + 1) ↦ c) = 0 := by
  simp only [tilt, ← mul_sum, sum_two_mul_sub, mul_zero]

lemma abundance_const (c : ℝ) : abundance (fun _ : Fin (M + 1) ↦ c) = (M + 1) * c := by
  simp [abundance]

/-! ### Strategies through the tilt -/

lemma tilt_eq (hM : M ≠ 0) (B : Fin (M + 1) → ℝ) :
    tilt B = 2 * M * ∑ j, ability M j * B j - M * abundance B := by
  simp only [tilt, abundance, ability, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  field_simp

-- The mean competitive ability is at most `1 / 2` exactly when the tilt is nonpositive.
lemma mca_le_half_iff {B : Fin (M + 1) → ℝ} (hB : 0 < abundance B) :
    mca B ≤ 1 / 2 ↔ tilt B ≤ 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h1 : mca B = 0 := by simp [mca, ability]
    have h2 : tilt B = 0 := by simp [tilt]
    rw [h1, h2]
    norm_num
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [mca, div_le_iff₀ hB, tilt_eq hM.ne']
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

-- The mean competitive ability is `1 / 2` exactly when the tilt vanishes, for `M ≠ 0`.
lemma mca_eq_half_iff (hM : M ≠ 0) {B : Fin (M + 1) → ℝ} (hB : 0 < abundance B) :
    mca B = 1 / 2 ↔ tilt B = 0 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  rw [mca, div_eq_iff hB.ne', tilt_eq hM]
  constructor
  · intro h; rw [h]; ring
  · intro h
    have : 2 * M * (∑ j, ability M j * B j - 1 / 2 * abundance B) = 0 := by linarith
    have h2 : (2 * M : ℝ) ≠ 0 := by positivity
    linarith [(mul_eq_zero.mp this).resolve_left h2]

lemma isStrategy_iff {B : Fin (M + 1) → ℝ} :
    IsStrategy B ↔ (∀ j, 0 ≤ B j) ∧ 0 < abundance B ∧ tilt B ≤ 0 := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, (mca_le_half_iff h1).mp h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, (mca_le_half_iff h1).mpr h2⟩

lemma isStrategy_const {c : ℝ} (hc : 0 < c) : IsStrategy (fun _ : Fin (M + 1) ↦ c) := by
  refine isStrategy_iff.mpr ⟨fun _ ↦ hc.le, ?_, (tilt_const c).le⟩
  rw [abundance_const]
  positivity

lemma isStrategy_one : IsStrategy (1 : Fin (M + 1) → ℝ) := isStrategy_const one_pos

instance : Nonempty (strategies M) := ⟨⟨1, isStrategy_one⟩⟩

lemma isStrategy_add {B C : Fin (M + 1) → ℝ} (hB : IsStrategy B) (hC : IsStrategy C) :
    IsStrategy (B + C) := by
  rw [isStrategy_iff] at hB hC ⊢
  refine ⟨fun j ↦ add_nonneg (hB.1 j) (hC.1 j), ?_, ?_⟩
  · rw [← abundanceₗ_apply, map_add]
    exact add_pos hB.2.1 hC.2.1
  · rw [← tiltₗ_apply, map_add]
    exact add_nonpos hB.2.2 hC.2.2

/-! ### The game -/

/-- **Discrete competitive-ability game.** The game of `n` species whose strategies are the
strategies of the discrete model with abilities `x_j = j / M`, and whose payoffs are `payoff`
(Eq (3)), as a `StrategicGame`; `StrategicGame.IsNash` is then the source's equilibrium point.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definitions 1 and 3 and Eq (3). -/
noncomputable def game (M n : ℕ) : StrategicGame (Fin n) fun _ ↦ strategies M where
  payoff k σ := payoff (fun ℓ ↦ (σ ℓ : Fin (M + 1) → ℝ)) k
  strategy_nonempty _ := inferInstance

/-- **Equilibrium strategy of the discrete competitive-ability game.** A map `B` giving the weight
`B j` of each ability `x_j` is an equilibrium strategy of the game of `n` species when it is
the strategy of some species in some equilibrium point (Nash equilibrium) of `game M n`.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definition 3. -/
def IsEquilibriumStrategy (M n : ℕ) (B : Fin (M + 1) → ℝ) : Prop :=
  ∃ σ : Fin n → strategies M, (game M n).IsNash σ ∧ ∃ k, (σ k : Fin (M + 1) → ℝ) = B

lemma payoff_eq {n : ℕ} (A : Fin n → Fin (M + 1) → ℝ) (k : Fin n) :
    payoff A k = PopulationContest.payoff (abundanceₗ M) (advₗ M) A k := by
  rw [PopulationContest.payoff, div_eq_inv_mul, map_sum, advₗ_apply, payoff]
  simp only [abundanceₗ_apply, adv, Finset.sum_apply]

lemma game_eq (n : ℕ) :
    game M n = PopulationContest.game (strategies M) (abundanceₗ M) (advₗ M) n := by
  simp only [game, PopulationContest.game, StrategicGame.mk.injEq]
  funext k σ
  exact payoff_eq _ k

lemma isEquilibriumStrategy_iff_contest (n : ℕ) (B : Fin (M + 1) → ℝ) :
    IsEquilibriumStrategy M n B ↔
      PopulationContest.IsEquilibriumStrategy (strategies M) (abundanceₗ M) (advₗ M) n B := by
  simp only [IsEquilibriumStrategy, PopulationContest.IsEquilibriumStrategy, game_eq]

lemma strategies_add_mem : ∀ x ∈ strategies M, ∀ y ∈ strategies M, x + y ∈ strategies M :=
  fun _ hx _ hy ↦ isStrategy_add hx hy

lemma abundanceₗ_pos : ∀ x ∈ strategies M, 0 < abundanceₗ M x := fun _ hx ↦ hx.2.1

/-! ### Net counts below and above an ability -/

-- The extension by zero of a map on the indices `0, …, M` to all of `ℕ`.
def ext (O : Fin (M + 1) → ℝ) (i : ℕ) : ℝ := if h : i < M + 1 then O ⟨i, h⟩ else 0

lemma ext_coe (O : Fin (M + 1) → ℝ) (j : Fin (M + 1)) : ext O j = O j := by
  simp [ext, j.isLt]

lemma ext_add (O P : Fin (M + 1) → ℝ) (i : ℕ) : ext (O + P) i = ext O i + ext P i := by
  unfold ext; split_ifs <;> simp

lemma ext_smul (c : ℝ) (O : Fin (M + 1) → ℝ) (i : ℕ) : ext (c • O) i = c * ext O i := by
  unfold ext; split_ifs <;> simp

-- The weight of `O` strictly below index `j` minus its weight strictly above.
def gap (O : Fin (M + 1) → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, ext O i - ∑ i ∈ Ioo j (M + 1), ext O i

lemma sum_Iio_eq (O : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    ∑ i ∈ Iio j, O i = ∑ i ∈ range j, ext O i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, sum_map]
  exact sum_congr rfl fun i _ ↦ (ext_coe O i).symm

lemma sum_Ioi_eq (O : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    ∑ i ∈ Ioi j, O i = ∑ i ∈ Ioo (j : ℕ) (M + 1), ext O i := by
  rw [← Fin.map_valEmbedding_Ioi, sum_map]
  exact sum_congr rfl fun i _ ↦ (ext_coe O i).symm

lemma adv_eq_sum_gap (B O : Fin (M + 1) → ℝ) : adv B O = ∑ j, B j * gap O j := by
  unfold adv gap
  exact sum_congr rfl fun j _ ↦ by rw [sum_Iio_eq, sum_Ioi_eq]

lemma sum_range_ext (O : Fin (M + 1) → ℝ) : ∑ i ∈ range (M + 1), ext O i = abundance O := by
  rw [abundance, ← Fin.sum_univ_eq_sum_range (ext O) (M + 1)]
  exact sum_congr rfl fun j _ ↦ ext_coe O j

-- Moving up one index adds the weights at both indices.
lemma gap_succ (O : Fin (M + 1) → ℝ) {j : ℕ} (hj : j + 1 ≤ M) :
    gap O (j + 1) = gap O j + ext O j + ext O (j + 1) := by
  have hI : Ioo j (M + 1) = insert (j + 1) (Ioo (j + 1) (M + 1)) := by
    ext i; simp only [mem_Ioo, mem_insert]; omega
  have hn : j + 1 ∉ Ioo (j + 1) (M + 1) := by simp
  unfold gap
  rw [sum_range_succ, hI, sum_insert hn]
  ring

lemma gap_zero (O : Fin (M + 1) → ℝ) : gap O 0 = ext O 0 - abundance O := by
  have hI : range (M + 1) = insert 0 (Ioo 0 (M + 1)) := by
    ext i; simp only [mem_range, mem_Ioo, mem_insert]; omega
  have hn : 0 ∉ Ioo 0 (M + 1) := by simp
  rw [← sum_range_ext, hI, sum_insert hn]
  simp [gap]

lemma gap_top (O : Fin (M + 1) → ℝ) : gap O M = abundance O - ext O M := by
  have hI : Ioo M (M + 1) = ∅ := by
    ext i; simp only [mem_Ioo, notMem_empty, iff_false, not_and, not_lt]; omega
  rw [← sum_range_ext, sum_range_succ]
  simp [gap, hI]

-- The sum of `gap O j` over the indices `j` is minus the tilt of `O`.
lemma sum_gap (O : Fin (M + 1) → ℝ) : ∑ j : Fin (M + 1), gap O j = -tilt O := by
  have h := adv_swap (fun _ ↦ (1 : ℝ)) O
  rw [adv_const, adv_eq_sum_gap] at h
  simpa using h

/-! ### Alternating maps -/

-- Two-periodicity: the value at `j + 2` equals the value at `j`.
def IsAlternating (O : Fin (M + 1) → ℝ) : Prop := ∀ j, j + 2 ≤ M → ext O (j + 2) = ext O j

lemma IsAlternating.add_succ {O : Fin (M + 1) → ℝ} (hO : IsAlternating O) :
    ∀ j, j + 1 ≤ M → ext O j + ext O (j + 1) = ext O 0 + ext O 1 := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show j + 1 + 1 = j + 2 by ring, hO j hj, ← ih (by omega)]
    ring

lemma IsAlternating.gap_eq {O : Fin (M + 1) → ℝ} (hO : IsAlternating O) :
    ∀ j, j ≤ M → gap O j = gap O 0 + j * (ext O 0 + ext O 1) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [gap_succ O hj, ih (by omega), add_assoc (gap O 0 + _), hO.add_succ j hj]
    push_cast
    ring

lemma IsAlternating.even_odd {O : Fin (M + 1) → ℝ} (hO : IsAlternating O) (j : ℕ) :
    (2 * j ≤ M → ext O (2 * j) = ext O 0) ∧ (2 * j + 1 ≤ M → ext O (2 * j + 1) = ext O 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [show 2 * (j + 1) = 2 * j + 2 by ring, hO _ (by omega)]
      exact ih.1 (by omega)
    · rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, hO _ (by omega)]
      exact ih.2 (by omega)

lemma isAlternating_of_even_odd {O : Fin (M + 1) → ℝ}
    (h0 : ∀ j, 2 * j ≤ M → ext O (2 * j) = ext O 0)
    (h1 : ∀ j, 2 * j + 1 ≤ M → ext O (2 * j + 1) = ext O 1) : IsAlternating O := by
  intro j hj
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · rw [show 2 * t + 2 = 2 * (t + 1) by ring, h0 _ (by omega), h0 _ (by omega)]
  · rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by ring, h1 _ (by omega), h1 _ (by omega)]

-- The alternating maps with zero tilt.
def balanced (M : ℕ) : Submodule ℝ (Fin (M + 1) → ℝ) where
  carrier := {O | IsAlternating O ∧ tilt O = 0}
  add_mem' {O P} hO hP := by
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [ext_add, ext_add, hO.1 j hj, hP.1 j hj]
    · rw [← tiltₗ_apply, map_add, tiltₗ_apply, tiltₗ_apply, hO.2, hP.2, add_zero]
  zero_mem' := ⟨fun j _ ↦ by simp [ext], by simp [tilt]⟩
  smul_mem' c O hO := by
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [ext_smul, ext_smul, hO.1 j hj]
    · rw [← tiltₗ_apply, map_smul, tiltₗ_apply, hO.2, smul_zero]

lemma mem_balanced {O : Fin (M + 1) → ℝ} : O ∈ balanced M ↔ IsAlternating O ∧ tilt O = 0 :=
  Iff.rfl

-- For a balanced map `O`, the weight below index `j` minus the weight above it is
-- `(O 0 + O 1) (2 j - M) / 2`.
lemma gap_eq_of_mem_balanced {O : Fin (M + 1) → ℝ} (hO : O ∈ balanced M) (j : ℕ)
    (hj : j ≤ M) : gap O j = (ext O 0 + ext O 1) * (2 * j - M) / 2 := by
  have hsum := sum_gap O
  rw [hO.2, neg_zero] at hsum
  have hg : ∀ i : Fin (M + 1), gap O i = gap O 0 + (i : ℕ) * (ext O 0 + ext O 1) :=
    fun i ↦ hO.1.gap_eq i (Nat.lt_succ_iff.mp i.isLt)
  simp only [hg, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul] at hsum
  have h2 := sum_two_mul_sub M
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have hM1 : (0 : ℝ) < M + 1 := by positivity
  have hg0 : gap O 0 = -(M * (ext O 0 + ext O 1)) / 2 := by
    have : (M + 1 : ℝ) * (2 * gap O 0 + M * (ext O 0 + ext O 1)) = 0 := by
      push_cast at hsum h2
      linear_combination 2 * hsum - (ext O 0 + ext O 1) * h2
    have := (mul_eq_zero.mp this).resolve_left hM1.ne'
    linarith
  rw [hO.1.gap_eq j hj, hg0]
  ring

-- The extremal weights of a balanced map agree.
lemma ext_zero_eq_ext_top_of_mem_balanced {O : Fin (M + 1) → ℝ} (hO : O ∈ balanced M) :
    ext O 0 = ext O M := by
  have h0 := gap_eq_of_mem_balanced hO 0 (Nat.zero_le _)
  have hM := gap_eq_of_mem_balanced hO M le_rfl
  rw [gap_zero] at h0
  rw [gap_top] at hM
  push_cast at h0 hM
  linarith

/-! ### Unbeatable strategies -/

-- A strategy of the form `1 + t • e` with `e` of zero abundance and zero tilt.
lemma isStrategy_one_add {e : Fin (M + 1) → ℝ} (he0 : abundance e = 0) (he1 : tilt e = 0)
    {t : ℝ} (ht : ∀ j, 0 ≤ 1 + t * e j) : IsStrategy (1 + t • e) := by
  refine isStrategy_iff.mpr ⟨fun j ↦ by simpa using ht j, ?_, ?_⟩
  · rw [← abundanceₗ_apply, map_add, map_smul, abundanceₗ_apply, abundanceₗ_apply, he0,
      smul_zero, add_zero, show (1 : Fin (M + 1) → ℝ) = fun _ ↦ 1 from rfl, abundance_const]
    positivity
  · rw [← tiltₗ_apply, map_add, map_smul, tiltₗ_apply, tiltₗ_apply, he1, smul_zero, add_zero,
      show (1 : Fin (M + 1) → ℝ) = fun _ ↦ 1 from rfl, tilt_const]

lemma abundance_single (a : Fin (M + 1)) : abundance (Pi.single a (1 : ℝ)) = 1 := by
  simp [abundance]

lemma tilt_single (a : Fin (M + 1)) :
    tilt (Pi.single a (1 : ℝ)) = 2 * (a : ℕ) - M := by
  simp [tilt, Pi.single_apply]

lemma adv_single (a : Fin (M + 1)) (O : Fin (M + 1) → ℝ) :
    adv (Pi.single a (1 : ℝ)) O = gap O a := by
  simp [adv_eq_sum_gap, Pi.single_apply]

-- An unbeatable strategy is balanced.
lemma mem_balanced_of_isUnbeatable {O : Fin (M + 1) → ℝ} (hO : IsStrategy O)
    (hU : PopulationContest.IsUnbeatable (strategies M) (advₗ M) O) : O ∈ balanced M := by
  -- the tilt vanishes: test against the uniform strategy
  have h1 : adv 1 O = -tilt O := by
    rw [adv_swap, show (1 : Fin (M + 1) → ℝ) = fun _ ↦ 1 from rfl, adv_const, one_mul]
  have htilt : tilt O = 0 := by
    have := hU 1 isStrategy_one
    rw [advₗ_apply, h1] at this
    linarith [(isStrategy_iff.mp hO).2.2]
  refine ⟨fun j hj ↦ ?_, htilt⟩
  -- second differences vanish: test against `1 ± (e_j - 2 e_{j+1} + e_{j+2}) / 2`
  set a : Fin (M + 1) := ⟨j, by omega⟩
  set b : Fin (M + 1) := ⟨j + 1, by omega⟩
  set c : Fin (M + 1) := ⟨j + 2, by omega⟩
  set e : Fin (M + 1) → ℝ := Pi.single a 1 + (-2 : ℝ) • Pi.single b 1 + Pi.single c 1
  have he0 : abundance e = 0 := by
    simp only [e, ← abundanceₗ_apply, map_add, map_smul]
    simp only [abundanceₗ_apply, abundance_single]
    norm_num
  have he1 : tilt e = 0 := by
    simp only [e, ← tiltₗ_apply, map_add, map_smul]
    simp only [tiltₗ_apply, tilt_single, a, b, c, smul_eq_mul]
    push_cast
    ring
  have hev : ∀ i, e i = (if i = a then 1 else 0) + (-2) * (if i = b then 1 else 0) +
      (if i = c then 1 else 0) := by
    intro i
    simp only [e, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hbound : ∀ i, -2 ≤ e i ∧ e i ≤ 1 := by
    intro i
    rw [hev]
    by_cases ha : i = a
    · subst ha; norm_num [hab, hac]
    · by_cases hb : i = b
      · subst hb; norm_num [hab.symm, hbc]
      · by_cases hc : i = c
        · subst hc; norm_num [hac.symm, hbc.symm]
        · norm_num [ha, hb, hc]
  have hadv_e : adv e O = ext O (j + 2) - ext O j := by
    simp only [e, ← advₗ_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    simp only [advₗ_apply, adv_single, a, b, c, smul_eq_mul]
    rw [gap_succ O (j := j + 1) (by omega), gap_succ O (j := j) (by omega)]
    ring
  have hplus := hU _ (isStrategy_one_add he0 he1 (t := 1 / 2) fun i ↦ by
    linarith [(hbound i).1])
  have hminus := hU _ (isStrategy_one_add he0 he1 (t := -(1 / 2)) fun i ↦ by
    linarith [(hbound i).2])
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, advₗ_apply, h1,
    htilt, hadv_e, smul_eq_mul] at hplus hminus
  linarith

-- A balanced strategy is unbeatable.
lemma isUnbeatable_of_mem_balanced {O : Fin (M + 1) → ℝ} (hO : IsStrategy O)
    (hW : O ∈ balanced M) : PopulationContest.IsUnbeatable (strategies M) (advₗ M) O := by
  intro B hB
  rw [advₗ_apply, adv_eq_sum_gap]
  have hg : ∀ j : Fin (M + 1), gap O j = (ext O 0 + ext O 1) / 2 * (2 * (j : ℕ) - M) :=
    fun j ↦ by rw [gap_eq_of_mem_balanced hW j (Nat.lt_succ_iff.mp j.isLt)]; ring
  have hsum : ∑ j, B j * gap O j = (ext O 0 + ext O 1) / 2 * tilt B := by
    simp only [hg, tilt, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  have hnn : 0 ≤ ext O 0 + ext O 1 := by
    have hext : ∀ i, 0 ≤ ext O i := by
      intro i
      unfold ext
      split_ifs
      exacts [(isStrategy_iff.mp hO).1 _, le_rfl]
    exact add_nonneg (hext 0) (hext 1)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (isStrategy_iff.mp hB).2.2

-- The unbeatable strategies are exactly the balanced ones.
lemma isUnbeatable_iff :
    ∀ O ∈ strategies M,
      PopulationContest.IsUnbeatable (strategies M) (advₗ M) O ↔ O ∈ balanced M :=
  fun _ hO ↦ ⟨mem_balanced_of_isUnbeatable hO, isUnbeatable_of_mem_balanced hO⟩

-- For `n ≥ 2` species, the equilibrium strategies are exactly the balanced strategies.
lemma isEquilibriumStrategy_iff_balanced {n : ℕ} (hn : 2 ≤ n)
    (B : Fin (M + 1) → ℝ) : IsEquilibriumStrategy M n B ↔ IsStrategy B ∧ B ∈ balanced M := by
  rw [isEquilibriumStrategy_iff_contest]
  exact PopulationContest.isEquilibriumStrategy_iff strategies_add_mem abundanceₗ_pos
    advₗ_self (balanced M) isUnbeatable_iff hn B

-- For `n ≥ 2` species, a profile is an equilibrium point exactly when all its strategies are
-- balanced.
lemma isNash_iff_balanced {n : ℕ} (hn : 2 ≤ n) (σ : Fin n → strategies M) :
    (game M n).IsNash σ ↔ ∀ k, (σ k : Fin (M + 1) → ℝ) ∈ balanced M := by
  rw [game_eq]
  exact PopulationContest.isNash_iff_forall_mem strategies_add_mem abundanceₗ_pos advₗ_self
    (balanced M) isUnbeatable_iff hn σ

-- With `M = 0` (a single ability `x_0 = 0 / 0 = 0`), every strategy is an equilibrium strategy
-- of the game of `n ≥ 2` species.
lemma isEquilibriumStrategy_of_eq_zero {n : ℕ} (hn : 2 ≤ n) {B : Fin (0 + 1) → ℝ}
    (hB : IsStrategy B) : IsEquilibriumStrategy 0 n B :=
  (isEquilibriumStrategy_iff_balanced hn B).mpr ⟨hB, fun _ hj ↦ by omega, by simp [tilt]⟩

/-! ### Odd and even `M` -/

-- For odd `M`, the balanced strategies are the positive constants.
lemma isStrategy_and_mem_balanced_iff_of_odd (hM : Odd M) (B : Fin (M + 1) → ℝ) :
    IsStrategy B ∧ B ∈ balanced M ↔ ∃ c, 0 < c ∧ ∀ j, B j = c := by
  constructor
  · rintro ⟨hB, hW⟩
    obtain ⟨t, ht⟩ := hM
    have h01 : ext B 0 = ext B 1 := by
      have h := (hW.1.even_odd t).2 (by omega)
      rw [← ht] at h
      exact (ext_zero_eq_ext_top_of_mem_balanced hW).trans h
    have hconst : ∀ j : Fin (M + 1), B j = ext B 0 := by
      intro j
      rw [← ext_coe B j]
      rcases Nat.even_or_odd' (j : ℕ) with ⟨s, hs | hs⟩
      · rw [hs]; exact (hW.1.even_odd s).1 (by omega)
      · rw [hs, h01]; exact (hW.1.even_odd s).2 (by omega)
    refine ⟨ext B 0, ?_, hconst⟩
    have hpos := (isStrategy_iff.mp hB).2.1
    rw [show B = fun _ ↦ ext B 0 from funext hconst, abundance_const] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  · rintro ⟨c, hc, hB⟩
    rw [show B = fun _ ↦ c from funext hB]
    refine ⟨isStrategy_const hc, fun j hj ↦ ?_, tilt_const c⟩
    simp [ext, show j + 2 < M + 1 by omega, show j < M + 1 by omega]

-- For `M ≠ 0`, the balanced strategies are those of mean ability `1 / 2` that are constant on
-- the even indices and on the odd indices.
lemma isStrategy_and_mem_balanced_iff_even_odd (hM0 : M ≠ 0) (B : Fin (M + 1) → ℝ) :
    IsStrategy B ∧ B ∈ balanced M ↔
      IsStrategy B ∧ mca B = 1 / 2 ∧
        (∀ (j : ℕ) (h : 2 * j < M + 1), B ⟨2 * j, h⟩ = B 0) ∧
        (∀ (j : ℕ) (h : 2 * j + 1 < M + 1), B ⟨2 * j + 1, h⟩ = B 1) := by
  have h1 : ((1 : Fin (M + 1)) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.one_mod_eq_one.mpr (by omega)]
  have hB0 : B 0 = ext B 0 := by simp [ext]
  have hB1 : B 1 = ext B 1 := by
    rw [← ext_coe B 1, h1]
  constructor
  · rintro ⟨hB, hW⟩
    refine ⟨hB, (mca_eq_half_iff hM0 hB.2.1).mpr hW.2, fun j h ↦ ?_, fun j h ↦ ?_⟩
    · rw [hB0, ← (hW.1.even_odd j).1 (by omega), ← ext_coe B ⟨2 * j, h⟩]
    · rw [hB1, ← (hW.1.even_odd j).2 (by omega), ← ext_coe B ⟨2 * j + 1, h⟩]
  · rintro ⟨hB, hmca, h0, h1'⟩
    refine ⟨hB, isAlternating_of_even_odd (fun j hj ↦ ?_) (fun j hj ↦ ?_),
      (mca_eq_half_iff hM0 hB.2.1).mp hmca⟩
    · have := h0 j (by omega)
      rw [← hB0, ← this, ← ext_coe B ⟨2 * j, by omega⟩]
    · have := h1' j (by omega)
      rw [← hB1, ← this, ← ext_coe B ⟨2 * j + 1, by omega⟩]

end Domains.Biology.Dynamics.CompetitiveAbility.Discrete
