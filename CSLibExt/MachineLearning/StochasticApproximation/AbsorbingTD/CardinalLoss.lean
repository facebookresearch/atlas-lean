/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.StochasticShortestPath

/-!
# Cardinal loss for finite row-loss sequences

Pure finite helpers for turning per-state eventual row loss into a
deterministic cardinality bound.
-/

@[expose] public section

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

open Cslib.Algorithms.Lean.MarkovDecision
open scoped BigOperators

variable {S : Type*} [Fintype S] [DecidableEq S] {A : Type*}

omit [DecidableEq S] in
/-- An antitone self-consistent finset sequence in which every point is
eventually absent must be empty at the cardinality of the ambient finite
type. More precisely, if `D (n + 1) ⊆ D n` and `D (n + 1) = F (D n)` for all
`n`, and for every `s` there is some `m` with `s ∉ D m`, then
`D (Fintype.card S) = ∅`. No hypothesis is made on `D 0`, on `F` outside the
realised sequence, or on any uniform bound for the witnesses `m`. -/
theorem descending_finset_empty_at_card
    (D : ℕ → Finset S) (F : Finset S → Finset S)
    (hanti : ∀ n, D (n + 1) ⊆ D n)
    (hrec : ∀ n, D (n + 1) = F (D n))
    (hevent : ∀ s, ∃ m, s ∉ D m) :
    D (Fintype.card S) = ∅ := by
  classical
  have hplus : ∀ (k m : ℕ), D (m + k) ⊆ D m := by
    intro k
    induction k with
    | zero =>
      intro m
      simp
    | succ k ih =>
      intro m
      have h1 : m + (k + 1) = (m + k) + 1 := by omega
      rw [h1]
      exact Finset.Subset.trans (hanti (m + k)) (ih m)
  have hle : ∀ (n m : ℕ), m ≤ n → D n ⊆ D m := by
    intro n m hmn
    obtain ⟨k, hk⟩ := Nat.le.dest hmn
    subst hk
    exact hplus k m
  have hstrict : ∀ n, D n ≠ ∅ → D (n + 1) ⊂ D n := by
    intro n hne
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hanti n, ?_⟩
    intro heq
    have hFfix : F (D n) = D n := by rw [← hrec n, heq]
    have hprop : ∀ j, D (n + j) = D n := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : n + (j + 1) = (n + j) + 1 := by omega
        rw [h1, hrec (n + j), ih, hFfix]
    obtain ⟨s, hs⟩ := (Finset.nonempty_iff_ne_empty).mpr hne
    obtain ⟨m₀, hm₀⟩ := hevent s
    have hsM : s ∈ D m₀ := by
      cases le_total m₀ n with
      | inl h => exact hle n m₀ h hs
      | inr h =>
        obtain ⟨j, hj⟩ := Nat.le.dest h
        subst hj
        rw [hprop j]
        exact hs
    exact hm₀ hsM
  have hcard : ∀ n, (D n).card ≤ Fintype.card S - n := by
    intro n
    induction n with
    | zero =>
      have h := Finset.card_le_card (Finset.subset_univ (D 0))
      rw [Finset.card_univ] at h
      simpa using h
    | succ n ih =>
      by_cases hne : D n = ∅
      · have hle0 : (D (n + 1)).card ≤ 0 := by
          have h :=
            Finset.card_le_card (show D (n + 1) ⊆ ∅ by simpa [hne] using hanti n)
          simpa using h
        omega
      · have hlt := Finset.card_lt_card (hstrict n hne)
        omega
  have hC := hcard (Fintype.card S)
  have hzero : (D (Fintype.card S)).card = 0 := by omega
  exact (Finset.card_eq_zero).mp hzero

/-- A substochastic transition matrix whose every row sum eventually drops
below one already drops below one at the cardinality of the finite state
type. More precisely, for `P = transitionMatrix M π` with `M.Substochastic`,
if for every `s` there is some `m` with row sum of `P ^ m` at `s` below one,
then the row sum of `P ^ Fintype.card S` at every `s` is below one. No
properness, uniform time, lower bound on transitions, or initial mass is
assumed. -/
theorem transition_row_loss_at_card
    (M : MDP S A ℝ) (π : S → A)
    (hM : M.Substochastic)
    (hevent : ∀ s, ∃ m : ℕ, ∑ t, (((transitionMatrix M π) ^ m) s t) < 1) :
    ∀ s, ∑ t, (((transitionMatrix M π) ^ (Fintype.card S)) s t) < 1 := by
  classical
  set P : Matrix S S ℝ := transitionMatrix M π with hP
  have hPeq : ∀ s j, P s j = M.prob s (π s) j := by
    intro s j
    simp [hP, transitionMatrix]
  have hPnn : ∀ s j, 0 ≤ P s j := by
    intro s j
    rw [hPeq s j]
    exact hM.1 s (π s) j
  have hrow1 : ∀ s, ∑ j, P s j ≤ 1 := by
    intro s
    have hcongr : ∑ j, P s j = ∑ j, M.prob s (π s) j :=
      Finset.sum_congr rfl (fun j _ => hPeq s j)
    rw [hcongr]
    exact hM.2 s (π s)
  have hpow := fun k => transitionMatrix_pow_nonneg_and_sum_le hM π k
  have hle1 : ∀ (n : ℕ) (s : S), ∑ t, (((P ^ n)) s t) ≤ 1 := by
    intro n s
    have h := (hpow n).2 s
    simpa [hP] using h
  have hr0 : ∀ s, ∑ t, (((P ^ 0)) s t) = 1 := by
    intro s
    rw [pow_zero]
    simp [Matrix.one_apply]
  have hrec_sum : ∀ (n : ℕ) (s : S),
      ∑ t, (((P ^ (n + 1))) s t) = ∑ j, P s j * (∑ t, (((P ^ n)) j t)) := by
    intro n s
    have hstep : (P ^ (n + 1)) = P * P ^ n := pow_succ' P n
    rw [hstep]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
  have hmono : ∀ (n : ℕ) (s : S),
      ∑ t, (((P ^ (n + 1))) s t) ≤ ∑ t, (((P ^ n)) s t) := by
    intro n
    induction n with
    | zero =>
      intro s
      rw [hr0 s]
      exact hle1 1 s
    | succ n ih =>
      intro s
      rw [hrec_sum (n + 1) s, hrec_sum n s]
      refine Finset.sum_le_sum (fun j _ => ?_)
      exact mul_le_mul_of_nonneg_left (ih j) (hPnn s j)
  have hanti : ∀ n, (Finset.univ.filter
      (fun s => ∑ t, (((P ^ (n + 1))) s t) = 1)) ⊆
      (Finset.univ.filter (fun s => ∑ t, (((P ^ n)) s t) = 1)) := by
    intro n s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    have hm := hmono n s
    have hb := hle1 n s
    linarith
  have hrow_le_next : ∀ (n : ℕ) (s : S),
      ∑ t, (((P ^ (n + 1))) s t) ≤ ∑ j, P s j := by
    intro n s
    rw [hrec_sum n s]
    refine Finset.sum_le_sum (fun j _ => ?_)
    calc P s j * (∑ t, (((P ^ n)) j t)) ≤ P s j * 1 :=
          mul_le_mul_of_nonneg_left (hle1 n j) (hPnn s j)
      _ = P s j := mul_one _
  have hrec : ∀ n, (Finset.univ.filter
      (fun s => ∑ t, (((P ^ (n + 1))) s t) = 1)) =
      (Finset.univ.filter (fun s =>
        ∑ j, P s j = 1 ∧ ∀ j, 0 < P s j → j ∈
          (Finset.univ.filter (fun u => ∑ t, (((P ^ n)) u t) = 1)))) := by
    intro n
    apply Finset.ext
    intro s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hr
      have hle_sum := hrow_le_next n s
      have hrow := hrow1 s
      have hroweq : ∑ j, P s j = 1 := by linarith
      refine ⟨hroweq, ?_⟩
      have hresid : ∑ j, P s j * (1 - ∑ t, (((P ^ n)) j t)) = 0 := by
        have h1 : ∑ j, P s j * (1 - ∑ t, (((P ^ n)) j t))
            = (∑ j, P s j) - ∑ t, (((P ^ (n + 1))) s t) := by
          rw [hrec_sum n s]
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        rw [hroweq, hr, sub_self] at h1
        exact h1
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ P s j * (1 - ∑ t, (((P ^ n)) j t)) := by
        intro j _
        apply mul_nonneg (hPnn s j)
        exact sub_nonneg.mpr (hle1 n j)
      have hzero :=
        (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hresid
      intro j hjpos
      have hterm := hzero j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hterm with h | h
      · exact absurd h (ne_of_gt hjpos)
      · linarith
    · intro hmem
      obtain ⟨hroweq, hsucc⟩ := hmem
      have hterm : ∀ j, P s j * (∑ t, (((P ^ n)) j t)) = P s j := by
        intro j
        by_cases hj : 0 < P s j
        · have hrj : ∑ t, (((P ^ n)) j t) = 1 := hsucc j hj
          rw [hrj, mul_one]
        · have hj0 : P s j = 0 := le_antisymm (not_lt.mp hj) (hPnn s j)
          rw [hj0, zero_mul]
      have hsum : ∑ t, (((P ^ (n + 1))) s t) = ∑ j, P s j := by
        rw [hrec_sum n s]
        exact Finset.sum_congr rfl (fun j _ => hterm j)
      rw [hsum, hroweq]
  have hevent' : ∀ s, ∃ m, s ∉ (Finset.univ.filter
      (fun u => ∑ t, (((P ^ m)) u t) = 1)) := by
    intro s
    obtain ⟨m, hm⟩ := hevent s
    refine ⟨m, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hcon
    linarith
  have hDempty := descending_finset_empty_at_card
    (fun n => Finset.univ.filter (fun u => ∑ t, (((P ^ n)) u t) = 1))
    (fun B => Finset.univ.filter (fun u =>
      ∑ j, P u j = 1 ∧ ∀ j, 0 < P u j → j ∈ B))
    hanti hrec hevent'
  intro s
  have hsout : s ∉ (Finset.univ.filter
      (fun u => ∑ t, (((P ^ (Fintype.card S))) u t) = 1)) := by
    simp [hDempty]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsout
  have hb := hle1 (Fintype.card S) s
  have hne : ∑ t, (((P ^ (Fintype.card S))) s t) ≠ 1 := hsout
  exact lt_of_le_of_ne hb hne

/-- A nonnegative matrix whose powers have vanishing row mass on a finset `R`
admits a strictly positive weight strictly contracted by `Q` on `R`. Take the
finite Green sum of row masses up to a uniform time where every row in `R`
has mass below one half; positivity comes from the mass-one zeroth term and
the defect telescopes to the terminal mass minus one. No bound off `R` and no
nonemptiness of `R` is needed. -/
theorem exists_positive_green_weight_of_row_decay
    (Q : Matrix S S ℝ) (R : Finset S)
    (hQ : ∀ i j, 0 ≤ Q i j)
    (hdecay : ∀ i ∈ R, Filter.Tendsto (fun k => ∑ j, ((Q ^ k) i j))
      Filter.atTop (_root_.nhds 0)) :
    ∃ w : S → ℝ, (∀ s, 0 < w s) ∧ ∀ i ∈ R, (∑ j, Q i j * w j) < w i := by
  classical
  have hr0 : ∀ s, ∑ j, (((Q ^ 0)) s j) = 1 := by
    intro s
    rw [pow_zero]
    simp [Matrix.one_apply]
  have hrec : ∀ k s, ∑ t, (((Q ^ (k + 1))) s t)
      = ∑ j, Q s j * (∑ t, (((Q ^ k)) j t)) := by
    intro k s
    have hstep : Q ^ (k + 1) = Q * Q ^ k := pow_succ' Q k
    conv_lhs => rw [hstep]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
  have hnn : ∀ k s, 0 ≤ ∑ t, (((Q ^ k)) s t) := by
    intro k
    induction k with
    | zero => intro s; rw [hr0 s]; exact zero_le_one
    | succ k ih =>
      intro s; rw [hrec k s]
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (hQ s j) (ih j))
  have hev : ∀ᶠ k in Filter.atTop, ∀ i ∈ R, ∑ j, (((Q ^ k)) i j) < 1 / 2 := by
    rw [Finset.eventually_all]
    intro i hi
    simpa using (hdecay i hi).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hev2 : ∀ᶠ k in Filter.atTop, (∀ i ∈ R, ∑ j, (((Q ^ k)) i j) < 1 / 2) ∧ 1 ≤ k := by
    exact Filter.Eventually.and hev (Filter.eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := Filter.Eventually.exists hev2
  refine ⟨fun s => ∑ k ∈ Finset.range N, ∑ j, (((Q ^ k)) s j), fun s => ?_, fun i hi => ?_⟩
  · have h0mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega : 0 < N)
    have hle : ∑ j, (((Q ^ 0)) s j) ≤ ∑ k ∈ Finset.range N, ∑ j, (((Q ^ k)) s j) :=
      Finset.single_le_sum (fun k _ => hnn k s) h0mem
    rw [hr0 s] at hle
    linarith
  · have hQw : (∑ j, Q i j * (∑ k ∈ Finset.range N, ∑ t, (((Q ^ k)) j t)))
        = ∑ k ∈ Finset.range N, (∑ t, (((Q ^ (k + 1))) i t)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => by simpa only [Finset.mul_sum] using (hrec k i).symm)
    have hshift : (∑ k ∈ Finset.range N, (∑ t, (((Q ^ (k + 1))) i t)))
        = (∑ k ∈ Finset.range N, (∑ t, (((Q ^ k)) i t)))
          + (∑ t, (((Q ^ N)) i t)) - 1 := by
      have h1 := Finset.sum_range_succ' (fun k => ∑ t, (((Q ^ k)) i t)) N
      have h2 := Finset.sum_range_succ (fun k => ∑ t, (((Q ^ k)) i t)) N
      have hf0 : ∑ t, (((Q ^ 0)) i t) = 1 := hr0 i
      linarith
    rw [hQw, hshift]
    have hNi := hN.1 i hi
    linarith

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
