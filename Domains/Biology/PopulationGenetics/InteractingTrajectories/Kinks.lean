/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.InteractingTrajectories.Resident
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slopes in `(-2k, k]` and at most `3k - 1` kinks per trajectory

This module proves the parts of Corollary 3.4 of Friedl, Nemkin and Tóbiás that bound the kinks, for
initial slopes in `{1, …, k}`.

By the line-envelope representation, an alive trajectory has the slope `v_i(s) = b_i - σ(s)`, with
`σ` the right slope of the envelope, which is nondecreasing. Lemma 4.1 (`slope_mem_Ioc`) bounds it:
`v_i(s) ≤ a_i ≤ k` because `b_i = σ(t_i) + a_i`; and `v_i(s) > -2k`, because otherwise the resident
`j` at `s`, born after `i` and steeper than the envelope by at most `k`, needs a time at least `1/k`
to climb from `1` below the envelope to it, during which `h_i` falls by at least `1` and so dies
before `s`. With integer initial slopes all slopes are integers, and at each resident change time
with `h_i > 0` the slope of `i` strictly decreases, so it takes at most `3k - 1` values there
(`card_kinks_le`); summing over the trajectories gives `k_n ≤ (3k - 1)(n + 1)` (`kinkCount_le`).

The algorithm computing all slope functions at declared cost `O(kn)` is in the module of the slope
walk.

## References

* K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and other
  algorithmic aspects of interacting trajectories*, Random Structures & Algorithms 69 (2026),
  e70087, https://doi.org/10.1002/rsa.70087; numbering of arXiv:2502.11561v4 (the version read).
-/

@[expose] public section

open Set Finset

namespace Domains.Biology.PopulationGenetics.InteractingTrajectories

variable {t a : ℕ → ℝ} {n : ℕ}

/-! ### The envelope's slopes increase -/

-- The envelope lies above its right tangent line at `s`.
private theorem env_ge_tangent (ℓ : ℕ → Line) (k : ℕ) (s u : ℝ) :
    env ℓ k s + envSlope ℓ k s * (u - s) ≤ env ℓ k u := by
  obtain ⟨r, hr, e1, e2⟩ := exists_top ℓ k s
  have := eval_le_env ℓ hr u
  have ev : (ℓ r).eval u = (ℓ r).eval s + (ℓ r).b * (u - s) := by unfold Line.eval; ring
  rw [← e1, ← e2]; linarith

private theorem envSlope_le_envLeftSlope (ℓ : ℕ → Line) (k : ℕ) {s u : ℝ} (h : s < u) :
    envSlope ℓ k s ≤ envLeftSlope ℓ k u := by
  obtain ⟨p, hp, e1, e2⟩ := exists_top ℓ k s
  refine le_inf' _ _ fun q hq => ?_
  obtain ⟨hqk, hqe⟩ := mem_tops.1 hq
  have h1 := eval_le_env ℓ hqk s
  have h2 := eval_le_env ℓ hp u
  have := Line.eval_sub_eval (ℓ q) (ℓ p) s u
  rw [← e2]
  rw [← e1] at h1
  rw [← hqe] at h2
  nlinarith [sub_pos.2 h]

private theorem envLeftSlope_le_envSlope (ℓ : ℕ → Line) (k : ℕ) (s : ℝ) :
    envLeftSlope ℓ k s ≤ envSlope ℓ k s := by
  obtain ⟨r, hr, e1, e2⟩ := exists_top ℓ k s
  rw [← e2]
  exact envLeftSlope_le (mem_tops.2 ⟨hr, e1⟩)

private theorem envSlope_mono (ℓ : ℕ → Line) (k : ℕ) {s u : ℝ} (h : s ≤ u) :
    envSlope ℓ k s ≤ envSlope ℓ k u := by
  rcases h.lt_or_eq with h | rfl
  · exact (envSlope_le_envLeftSlope ℓ k h).trans (envLeftSlope_le_envSlope ℓ k u)
  · exact le_rfl

/-! ### The slopes of the trajectories -/

private theorem slope_eq_of_alive (ht : IsOrderedInput n t a) {s : ℝ} (hs : 0 ≤ s) {i : ℕ}
    (hal : (state n t a (stateIndex n t a s)).Alive i) :
    slope n t a i s = (line t a i).b - envSlope (line t a) n s := by
  rw [slope, (inv_state ht _).alive_slope i hal, envSlope_at_state ht hs]

private theorem slope_eq_zero_of_not_alive (ht : IsOrderedInput n t a) {s : ℝ} {i : ℕ}
    (hal : ¬(state n t a (stateIndex n t a s)).Alive i) : slope n t a i s = 0 :=
  ((inv_state ht _).other i hal).2

private theorem alive_of_height_pos (ht : IsOrderedInput n t a) {s : ℝ} {i : ℕ}
    (h : 0 < height n t a i s) : (state n t a (stateIndex n t a s)).Alive i := by
  by_contra hal
  have := (inv_state ht (stateIndex n t a s)).other i hal
  simp only [height, this.1, this.2, zero_mul, add_zero] at h
  exact lt_irrefl 0 h

-- An alive trajectory with a negative slope at `s ≥ 0` has a positive height at `s`.
private theorem height_pos_of_slope_neg (ht : IsOrderedInput n t a) {s : ℝ} (hs : 0 ≤ s) {i : ℕ}
    (hal : (state n t a (stateIndex n t a s)).Alive i) (hneg : slope n t a i s < 0) :
    0 < height n t a i s := by
  obtain ⟨hle, hgt⟩ := state_spec (n := n) (t := t) (a := a) hs
  set S := state n t a (stateIndex n t a s)
  have hI : Inv (t := t) (a := a) n S := inv_state ht _
  have hneg' : S.slope i < 0 := hneg
  have hh : 0 < S.height i := by
    rcases hI.alive_pos i hal with h | ⟨-, h⟩
    · exact h
    · exact absurd h (not_lt.2 hneg'.le)
  have hc := hgt _ (mem_candidates.2 (Or.inr (Or.inr ⟨i, hal, hneg', rfl⟩)))
  have : (s - S.time) * -S.slope i < S.height i := by
    have := (lt_div_iff₀ (neg_pos.2 hneg')).1 (by linarith : s - S.time < S.height i / -S.slope i)
    linarith
  change 0 < S.height i + S.slope i * (s - S.time)
  nlinarith

private theorem b_sub_envSlope_birth (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) :
    (line t a i).b - envSlope (line t a) n (birth t i) = if i = 0 then 0 else a i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have hb : birth t 0 = 0 := by simp [birth]
    rw [hb, envSlope_zero_time ht, line_zero]; simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hb : birth t (k + 1) = t (k + 1) := by simp [birth]
    rw [hb, envSlope_eq_of_le ht (k := k) (m := n) (by omega) le_rfl fun _ => le_rfl, line_succ]
    simp

-- The slope `b_j` of a line is at most the envelope's right slope at its birth plus `k`.
private theorem b_le_envSlope_birth_add (ht : IsOrderedInput n t a) {k : ℝ} (hk0 : 0 ≤ k)
    (hk : ∀ i, 1 ≤ i → i ≤ n → a i ≤ k) {j : ℕ} (hj : j ≤ n) :
    (line t a j).b ≤ envSlope (line t a) n (birth t j) + k := by
  have := b_sub_envSlope_birth ht hj
  split_ifs at this with h0
  · linarith
  · have := hk j (by omega) hj; linarith

/-- **Slopes of interacting trajectories with initial slopes at most $k$.** Let the input of size
$n$ be ordered, and let $k > 0$ with $a_i \le k$ for every $1 \le i \le n$. Then
$-2k < v_i(s) \le k$ for every $i \le n$ and every $s \ge 0$.

The source states this for non-degenerate ordered inputs; here every ordered input is covered
(derived here).

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Lemma 4.1; numbering of arXiv:2502.11561v4 (the version read). -/
theorem slope_mem_Ioc (ht : IsOrderedInput n t a) {k : ℝ} (hk0 : 0 < k)
    (hk : ∀ i, 1 ≤ i → i ≤ n → a i ≤ k) {i : ℕ} (hi : i ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    -2 * k < slope n t a i s ∧ slope n t a i s ≤ k := by
  by_cases hal : (state n t a (stateIndex n t a s)).Alive i
  swap
  · rw [slope_eq_zero_of_not_alive ht hal]; constructor <;> linarith
  have hI := inv_state ht (stateIndex n t a s)
  have hσ := envSlope (line t a) n
  -- the birth is before `s`
  have hbs : birth t i ≤ s := by
    obtain ⟨hle, -⟩ := state_spec (n := n) (t := t) (a := a) hs
    unfold birth
    split_ifs with h0
    · exact hs
    · exact (hI.born_time i (by omega) hal.1).trans hle
  have hbi := b_sub_envSlope_birth ht hi
  have hbi' : envSlope (line t a) n (birth t i) ≤ (line t a i).b := by
    split_ifs at hbi with h0
    · linarith
    · linarith [ht.2.2 i (by omega) hi]
  have hmono := envSlope_mono (line t a) n hbs
  rw [slope_eq_of_alive ht hs hal]
  refine ⟨?_, ?_⟩
  · -- the lower bound
    by_contra hlow
    push Not at hlow
    have hneg : slope n t a i s < 0 := by rw [slope_eq_of_alive ht hs hal]; linarith
    have hpos := height_pos_of_slope_neg ht hs hal hneg
    rw [height_eq_clHeight ht hi hs, clHeight, ite_eq_right (not_lt.2 hbs)] at hpos
    have hq : 0 < (line t a i).eval s - env (line t a) n s + 1 := by
      rcases le_or_gt ((line t a i).eval s - env (line t a) n s + 1) 0 with h | h
      · rw [max_eq_left h] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact h
    set j := topIndex (line t a) n s
    obtain ⟨hjt, hjb⟩ := topIndex_mem (line t a) n s
    have hjn : j ≤ n := (mem_tops.1 hjt).1
    have hbj := b_le_envSlope_birth_add ht hk0.le hk hjn
    rcases le_or_gt (birth t j) (birth t i) with hji | hji
    · have := envSlope_mono (line t a) n hji
      linarith
    · have hj0 : j ≠ 0 := by
        rintro h0
        rw [h0] at hji
        have : birth t 0 = 0 := by simp [birth]
        rw [this] at hji
        exact absurd hji (not_lt.2 (by
          unfold birth; split_ifs with h; · exact le_rfl
          · exact t_nonneg ht (by omega) hi))
      have hbjs : birth t j < s := by
        rcases birth_le_of_mem_tops ht hjt with h | h
        · exact h
        · exact absurd h hj0
      have hbjd := b_sub_envSlope_birth ht hjn
      rw [ite_eq_right hj0] at hbjd
      have haj := hk j (by omega) hjn
      -- `ℓ_j` climbs from `1` below the envelope to it, so `s - t_j ≥ 1/k`
      have hqj0 : (line t a j).eval (birth t j) - env (line t a) n (birth t j) + 1 = 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hb : birth t (m + 1) = t (m + 1) := by simp [birth]
        rw [hm, hb, eval_succ_start, env_eq_of_le ht (k := m) (m := n) (by omega) (by omega)
          fun _ => le_rfl]
        ring
      have htan := env_ge_tangent (line t a) n (birth t j) s
      have hevj := Line.eval_sub_eval (line t a j) (line t a j) (birth t j) s
      have hjs : (line t a j).eval s = env (line t a) n s := (mem_tops.1 hjt).2
      have hlj : (line t a j).eval s =
          (line t a j).eval (birth t j) + (line t a j).b * (s - birth t j) := by
        unfold Line.eval; ring
      have hli : (line t a i).eval s =
          (line t a i).eval (birth t j) + (line t a i).b * (s - birth t j) := by
        unfold Line.eval; ring
      have hle1 := eval_le_env (line t a) hi (birth t j)
      have hgap : 1 ≤ k * (s - birth t j) := by
        nlinarith [mul_le_mul_of_nonneg_right haj (sub_nonneg.2 hbjs.le)]
      have hjb' : (line t a j).b = envSlope (line t a) n s := hjb
      nlinarith [mul_le_mul_of_nonneg_right
        (show (line t a i).b - envSlope (line t a) n (birth t j) ≤ -k by
        linarith) (sub_nonneg.2 hbjs.le)]
  · -- the upper bound
    have : (line t a i).b - envSlope (line t a) n (birth t i) ≤ k := by
      split_ifs at hbi with h0
      · linarith
      · rw [hbi]; exact hk i (by omega) hi
    linarith

/-! ### Integer slopes and at most `3k - 1` kinks per trajectory -/

private theorem line_b_int (hint : ∀ i, 1 ≤ i → i ≤ n → ∃ z : ℤ, a i = z) {j : ℕ} (hj : j ≤ n) :
    ∃ z : ℤ, (line t a j).b = z := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => exact ⟨0, by simp [line_zero]⟩
    | succ m =>
      rw [line_succ]
      obtain ⟨r, hr, -, e2⟩ := exists_top (line t a) m (t (m + 1))
      obtain ⟨z1, hz1⟩ := ih r (by omega) (by omega)
      obtain ⟨z2, hz2⟩ := hint (m + 1) (by omega) hj
      refine ⟨z1 + z2, ?_⟩
      simp only
      rw [← e2, hz1, hz2]
      push_cast
      ring

private theorem envSlope_int (hint : ∀ i, 1 ≤ i → i ≤ n → ∃ z : ℤ, a i = z) (s : ℝ) :
    ∃ z : ℤ, envSlope (line t a) n s = z := by
  obtain ⟨r, hr, -, e2⟩ := exists_top (line t a) n s
  obtain ⟨z, hz⟩ := line_b_int hint hr
  exact ⟨z, by rw [← e2, hz]⟩

private theorem birth_lt_of_height_pos (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) {r : ℝ}
    (hr : 0 < r) (h : 0 < height n t a i r) : birth t i < r := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have : birth t 0 = 0 := by simp [birth]
    rw [this]; exact hr
  · by_contra hle
    push Not at hle
    rw [height_eq_clHeight ht hi hr.le, clHeight] at h
    split_ifs at h with hlt
    · exact lt_irrefl 0 h
    · have heq : r = birth t i := le_antisymm hle (not_lt.1 hlt)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hb : birth t (m + 1) = t (m + 1) := by simp [birth]
      rw [heq, hb, eval_succ_start, env_eq_of_le ht (k := m) (m := n) (by omega) le_rfl
        fun _ => le_rfl] at h
      simp at h

/-- **At most $3k - 1$ kinks for each interacting trajectory.** Let the input of size $n$ be ordered
with every initial slope $a_i$, $1 \le i \le n$, an integer in $\{1, \ldots, k\}$. For every
$i \le n$, every finite set of resident change times $r$ with $h_i(r) > 0$ has at most $3k - 1$
elements.

The source states this for non-degenerate ordered inputs; here every ordered input is covered
(derived here).

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, proof of Corollary 3.4 (Section 4.3); numbering of
arXiv:2502.11561v4 (the version read). -/
theorem card_kinks_le (ht : IsOrderedInput n t a) {k : ℕ}
    (hk : ∀ i, 1 ≤ i → i ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ a i = m) {i : ℕ} (hi : i ≤ n)
    (F : Finset ℝ) (hF : ∀ r ∈ F, IsResidentChangeTime n t a r ∧ 0 < height n t a i r) :
    F.card ≤ 3 * k - 1 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
  · simp
  have hint : ∀ i, 1 ≤ i → i ≤ n → ∃ z : ℤ, a i = z := fun i h1 h2 => by
    obtain ⟨m, -, -, e⟩ := hk i h1 h2; exact ⟨m, by rw [e]; push_cast; rfl⟩
  have hkR : ∀ i, 1 ≤ i → i ≤ n → a i ≤ (k : ℝ) := fun i h1 h2 => by
    obtain ⟨m, -, hm, e⟩ := hk i h1 h2; rw [e]; exact_mod_cast hm
  -- a resident change time exists, so `n ≥ 1` and `k ≥ 1`
  have hn : 1 ≤ n := by
    obtain ⟨j, hj1, hjn, -⟩ := (hF r₀ hr₀).1; omega
  have hk1 : 1 ≤ k := by obtain ⟨m, hm1, hmk, -⟩ := hk 1 le_rfl hn; omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  -- facts at each time of `F`
  have hpos : ∀ r ∈ F, 0 < r := fun r hr =>
    ((continuedLines_representation ht).2.1 r).1 (hF r hr).1 |>.1
  have hjump : ∀ r ∈ F, envLeftSlope (line t a) n r < envSlope (line t a) n r := fun r hr =>
    ((continuedLines_representation ht).2.1 r).1 (hF r hr).1 |>.2
  have hslope : ∀ r ∈ F, slope n t a i r = (line t a i).b - envSlope (line t a) n r :=
    fun r hr => slope_eq_of_alive ht (hpos r hr).le (alive_of_height_pos ht (hF r hr).2)
  have hdec : ∀ r ∈ F, ∀ r' ∈ F, r < r' → slope n t a i r' < slope n t a i r := by
    intro r hr r' hr' hlt
    rw [hslope r hr, hslope r' hr']
    linarith [hjump r' hr', envSlope_le_envLeftSlope (line t a) n hlt]
  have hupper : ∀ r ∈ F, slope n t a i r < k := by
    intro r hr
    have hb := birth_lt_of_height_pos ht hi (hpos r hr) (hF r hr).2
    have h1 := envSlope_le_envLeftSlope (line t a) n hb
    have h2 := b_sub_envSlope_birth ht hi
    have h3 : (line t a i).b - envSlope (line t a) n (birth t i) ≤ k := by
      split_ifs at h2 with h0
      · rw [h2]; exact hkpos.le
      · rw [h2]; exact hkR i (by omega) hi
    rw [hslope r hr]
    linarith [hjump r hr]
  have hlower : ∀ r ∈ F, -2 * (k : ℝ) < slope n t a i r := fun r hr =>
    (slope_mem_Ioc ht hkpos hkR hi (hpos r hr).le).1
  -- the slopes at the times of `F` are distinct integers in `(-2k, k)`
  have hz : ∀ r ∈ F, slope n t a i r = (⌊slope n t a i r⌋ : ℝ) := by
    intro r hr
    obtain ⟨zb, hzb⟩ := line_b_int hint hi
    obtain ⟨zs, hzs⟩ := envSlope_int hint r
    rw [hslope r hr, hzb, hzs]
    push_cast [← Int.cast_sub, Int.floor_intCast]
    rfl
  have hmaps : ∀ r ∈ F, ⌊slope n t a i r⌋ ∈ Finset.Ioo (-2 * (k : ℤ)) k := by
    intro r hr
    have h1 := hlower r hr
    have h2 := hupper r hr
    rw [hz r hr] at h1 h2
    rw [Finset.mem_Ioo]
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2
  have hinj : Set.InjOn (fun r => ⌊slope n t a i r⌋) F := by
    intro r hr r' hr' he
    simp only at he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hdec r hr r' hr' h
      rw [hz r hr, hz r' hr', he] at this
      exact lt_irrefl _ this
    · have := hdec r' hr' r hr h
      rw [hz r hr, hz r' hr', he] at this
      exact lt_irrefl _ this
  have := Finset.card_le_card_of_injOn (fun r => ⌊slope n t a i r⌋) (fun r hr => hmaps r hr) hinj
  rw [Int.card_Ioo] at this
  omega

/-- **At most $(3k - 1)(n + 1)$ kinks of interacting trajectories.** Let the input of size $n$ be
ordered with every initial slope $a_i$, $1 \le i \le n$, an integer in $\{1, \ldots, k\}$. Then the
number $k_n$ of kinks at resident change times is at most $(3k - 1)(n + 1)$.

Source: derived here, for the kinks of Friedl, Nemkin and Tóbiás (Random Structures & Algorithms 69
(2026) e70087, https://doi.org/10.1002/rsa.70087, proof of Corollary 3.4; numbering of
arXiv:2502.11561v4 (the version read)), which bounds there the kinks of each trajectory by $3k - 1$.
-/
theorem kinkCount_le (ht : IsOrderedInput n t a) {k : ℕ}
    (hk : ∀ i, 1 ≤ i → i ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ a i = m) :
    kinkCount n t a ≤ (3 * k - 1) * (n + 1) := by
  rw [kinkCount_eq ht]
  set f : ℝ → ℕ := fun s => ((range (n + 1)).filter fun i => 0 < height n t a i s).card
  set P : Set ℝ := {s | IsResidentChangeTime n t a s}
  change ∑ᶠ s ∈ P, f s ≤ _
  rw [← finsum_mem_inter_support]
  by_cases hfin : (P ∩ Function.support f).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    set C := hfin.toFinset
    calc ∑ s ∈ C, f s
        = ∑ i ∈ range (n + 1), (C.filter fun s => 0 < height n t a i s).card := by
          simp only [f, Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ _i ∈ range (n + 1), (3 * k - 1) := by
          refine Finset.sum_le_sum fun i hi => card_kinks_le ht hk
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) _ fun r hr => ?_
          obtain ⟨hrC, hrh⟩ := Finset.mem_filter.1 hr
          exact ⟨(hfin.mem_toFinset.1 hrC).1, hrh⟩
      _ = (3 * k - 1) * (n + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  · rw [finsum_mem_eq_zero_of_infinite (by rwa [Set.inter_assoc, Set.inter_self])]
    exact Nat.zero_le _

end Domains.Biology.PopulationGenetics.InteractingTrajectories
