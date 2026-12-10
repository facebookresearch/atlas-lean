/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.InteractingTrajectories.System
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The continued-lines representation

The continued-lines representation of Friedl, Nemkin and Tóbiás (Section 2.1) replaces the
trajectories by lines: `ℓ_0` passes through `(0, 1)` with slope `0`, and `ℓ_{k+1}` starts one below
the upper envelope `ℓ^r_k = max(ℓ_0, …, ℓ_k)` at the birth time `t_{k+1}`, with the right slope of
`ℓ^r_k` there plus `a_{k+1}` as its slope. Lines are evaluated as full lines: a line lies below the
envelope of the earlier lines up to its birth time (`eval_succ_lt_env`), so including it earlier
changes no envelope there.

The key step, `height_eq_clHeight`, is the first part of Lemma 2.7 for every ordered input: the
height of the event-driven system is `h_i(s) = max(0, ℓ_i(s) - ℓ^r(s) + 1)` from the birth time on,
and `0` before. Lemma 2.7 is stated as `continuedLines_representation`, in the module `Resident`.
Its proof uses an invariant `Inv` of the states: each alive index `j` has height
`ℓ_j(τ) - ℓ^r(τ) + 1` and slope `b_j - σ(τ)`, with `σ` the envelope's right slope, and each dead
index lies at least `1` below some line from then on. The invariant holds initially and is preserved
by every step; termination comes from the potential
`3 · #unborn + #alive + #(alive with a positive slope)`, which decreases at every event, so that no
event is left after `3 n + 2` steps (`nextTime_state_fuel`).

Lemma 2.7 is stated for non-degenerate inputs. The identity holds for every ordered input, because
the events at a common time are processed together, consistently with the envelope's right slope.

## References

* K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and other
  algorithmic aspects of interacting trajectories*, Random Structures & Algorithms 69 (2026),
  e70087, https://doi.org/10.1002/rsa.70087; numbering of arXiv:2502.11561v4 (the version read).
-/

@[expose] public section

open Set Finset

namespace Domains.Biology.PopulationGenetics.InteractingTrajectories

-- A line through the point `(start, y)` with slope `b`, standing for a half-line from `start` on.
structure Line where
  start : ℝ
  y : ℝ
  b : ℝ

namespace Line

-- The value `y + b (s - start)` of a line at the time `s`.
def eval (ℓ : Line) (s : ℝ) : ℝ := ℓ.y + ℓ.b * (s - ℓ.start)

-- The difference of two lines changes linearly.
theorem eval_sub_eval (ℓ m : Line) (s u : ℝ) :
    ℓ.eval u - m.eval u = ℓ.eval s - m.eval s + (ℓ.b - m.b) * (u - s) := by
  unfold eval; ring

end Line

-- The upper envelope `max_{j ≤ k} ℓ_j(s)` of the lines `ℓ_0, …, ℓ_k`, as full lines.
noncomputable def env (ℓ : ℕ → Line) (k : ℕ) (s : ℝ) : ℝ :=
  (range (k + 1)).sup' nonempty_range_add_one fun j => (ℓ j).eval s

-- The indices `j ≤ k` of the lines on the envelope at `s`.
noncomputable def tops (ℓ : ℕ → Line) (k : ℕ) (s : ℝ) : Finset ℕ :=
  (range (k + 1)).filter fun j => (ℓ j).eval s = env ℓ k s

-- Some line is on the envelope.
theorem tops_nonempty (ℓ : ℕ → Line) (k : ℕ) (s : ℝ) : (tops ℓ k s).Nonempty := by
  obtain ⟨j, hj, e⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := k))
    fun j => (ℓ j).eval s
  exact ⟨j, mem_filter.2 ⟨hj, e.symm⟩⟩

-- The right slope of the envelope at `s`: the largest slope of the lines on it.
noncomputable def envSlope (ℓ : ℕ → Line) (k : ℕ) (s : ℝ) : ℝ :=
  (tops ℓ k s).sup' (tops_nonempty ℓ k s) fun j => (ℓ j).b

variable (t a : ℕ → ℝ)

-- The birth time `t i` of the index `i ≥ 1`, and `0` for the index `0`.
def birth (i : ℕ) : ℝ := if i = 0 then 0 else t i

-- The lines `ℓ_0, …, ℓ_k` at the indices up to `k`, and `ℓ_0` at the other indices.
noncomputable def linesUpTo : ℕ → ℕ → Line
  | 0 => fun _ => ⟨0, 1, 0⟩
  | k + 1 =>
    let ℓ := linesUpTo k
    Function.update ℓ (k + 1)
      ⟨t (k + 1), env ℓ k (t (k + 1)) - 1, envSlope ℓ k (t (k + 1)) + a (k + 1)⟩

/-- **Continued lines of interacting trajectories.** The lines $\ell_0, \ell_1, \ldots$ of the
continued-lines representation: $\ell_0$ passes through $(0, 1)$ with slope $0$, and $\ell_{k+1}$
passes through $(t_{k+1}, \ell^r_k(t_{k+1}) - 1)$ with slope $\sigma_k(t_{k+1}) + a_{k+1}$, where
$\ell^r_k$ is the upper envelope of $\ell_0, \ldots, \ell_k$ and $\sigma_k$ its right slope.

Source: introduced here, for the half-lines of Friedl, Nemkin and Tóbiás (Random Structures &
Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Section 2.1; numbering of
arXiv:2502.11561v4 (the version read)), which are stated there for a non-degenerate input, with the
derivative $(\ell^r_k)'(t_{k+1})$ in place of the right slope. -/
noncomputable def line (j : ℕ) : Line := linesUpTo t a j j

private theorem linesUpTo_of_le {j k : ℕ} (h : j ≤ k) : linesUpTo t a k j = line t a j := by
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            rfl
  | succ k ih =>
    rcases h.lt_or_eq with h | rfl
    · simp only [linesUpTo]
      rw [Function.update_of_ne (by omega), ih (by omega)]
    · rfl

private theorem env_linesUpTo (k : ℕ) (s : ℝ) : env (linesUpTo t a k) k s = env (line t a) k s := by
  unfold env
  refine sup'_congr _ rfl fun j hj => ?_
  rw [linesUpTo_of_le t a (by simpa [Nat.lt_succ_iff] using hj)]

private theorem tops_linesUpTo (k : ℕ) (s : ℝ) :
    tops (linesUpTo t a k) k s = tops (line t a) k s := by
  unfold tops
  refine filter_congr fun j hj => ?_
  rw [linesUpTo_of_le t a (by simpa [Nat.lt_succ_iff] using hj), env_linesUpTo]

private theorem envSlope_linesUpTo (k : ℕ) (s : ℝ) :
    envSlope (linesUpTo t a k) k s = envSlope (line t a) k s := by
  unfold envSlope
  simp only [tops_linesUpTo]
  refine sup'_congr _ rfl fun j hj => ?_
  have : j ≤ k := by
    have := (mem_filter.1 hj).1; simpa [Nat.lt_succ_iff] using this
  rw [linesUpTo_of_le t a this]

-- The line `ℓ_0`.
theorem line_zero : line t a 0 = ⟨0, 1, 0⟩ := rfl

-- The recursion defining the lines.
theorem line_succ (k : ℕ) : line t a (k + 1) =
    ⟨t (k + 1), env (line t a) k (t (k + 1)) - 1,
      envSlope (line t a) k (t (k + 1)) + a (k + 1)⟩ := by
  simp only [line, linesUpTo, Function.update_self, env_linesUpTo, envSlope_linesUpTo]

private theorem line_start (j : ℕ) : (line t a j).start = birth t j := by
  cases j with
  | zero => rfl
  | succ k => simp [line_succ, birth]

/-! ### The envelope -/

section Envelope

variable (ℓ : ℕ → Line)

-- Each line is at most the envelope.
theorem eval_le_env {j k : ℕ} (h : j ≤ k) (s : ℝ) : (ℓ j).eval s ≤ env ℓ k s :=
  le_sup' (fun j => (ℓ j).eval s) (mem_range.2 (by omega))

private theorem exists_eq_env (k : ℕ) (s : ℝ) : ∃ j ≤ k, (ℓ j).eval s = env ℓ k s := by
  obtain ⟨j, hj⟩ := tops_nonempty ℓ k s
  obtain ⟨h1, h2⟩ := mem_filter.1 hj
  exact ⟨j, by simpa [Nat.lt_succ_iff] using h1, h2⟩

-- Some line on the envelope has the largest slope of those on it.
theorem exists_top (k : ℕ) (s : ℝ) :
    ∃ r ≤ k, (ℓ r).eval s = env ℓ k s ∧ (ℓ r).b = envSlope ℓ k s := by
  obtain ⟨r, hr, e⟩ := exists_mem_eq_sup' (tops_nonempty ℓ k s) fun j => (ℓ j).b
  obtain ⟨h1, h2⟩ := mem_filter.1 hr
  exact ⟨r, by simpa [Nat.lt_succ_iff] using h1, h2, e.symm⟩

-- The slope of a top line is at most the right slope.
theorem b_le_envSlope {j k : ℕ} (h : j ≤ k) {s : ℝ} (he : (ℓ j).eval s = env ℓ k s) :
    (ℓ j).b ≤ envSlope ℓ k s :=
  le_sup' (fun j => (ℓ j).b) (mem_filter.2 ⟨mem_range.2 (by omega), he⟩)

-- The envelope is at most every common upper bound of the lines.
theorem env_le_of_forall {k : ℕ} {s c : ℝ} (h : ∀ j ≤ k, (ℓ j).eval s ≤ c) : env ℓ k s ≤ c :=
  sup'_le _ _ fun j hj => h j (by simpa [Nat.lt_succ_iff] using hj)

private theorem env_mono {j k : ℕ} (h : j ≤ k) (s : ℝ) : env ℓ j s ≤ env ℓ k s :=
  env_le_of_forall ℓ fun _ hi => eval_le_env ℓ (hi.trans h) s

-- Adding a line to the envelope takes a maximum.
theorem env_succ (k : ℕ) (s : ℝ) : env ℓ (k + 1) s = max (env ℓ k s) ((ℓ (k + 1)).eval s) := by
  apply le_antisymm
  · refine env_le_of_forall ℓ fun j hj => ?_
    rcases hj.lt_or_eq with hj | rfl
    · exact le_max_of_le_left (eval_le_env ℓ (by omega) s)
    · exact le_max_right _ _
  · exact max_le (env_mono ℓ (by omega) s) (eval_le_env ℓ le_rfl s)

end Envelope

-- A maximum over the lines is at most `c` when each line is at most `c` or below another line.
private theorem env_le_of_forall_or_lt (ℓ : ℕ → Line) {k : ℕ} {s c : ℝ}
    (h : ∀ j ≤ k, (ℓ j).eval s ≤ c ∨ ∃ i ≤ k, (ℓ j).eval s < (ℓ i).eval s) : env ℓ k s ≤ c := by
  obtain ⟨j, hj, e⟩ := exists_eq_env ℓ k s
  rcases h j hj with h | ⟨i, hi, hlt⟩
  · rwa [← e]
  · exact absurd (hlt.trans_le ((eval_le_env ℓ hi s).trans e.symm.le)) (lt_irrefl _)

-- The continued-lines height: `0` before the birth, then `max 0 (ℓ_i(s) - ℓ^r(s) + 1)`.
noncomputable def clHeight (n : ℕ) (i : ℕ) (s : ℝ) : ℝ :=
  if s < birth t i then 0 else max 0 ((line t a i).eval s - env (line t a) n s + 1)

/-! ### The invariant of the simulation -/

variable {t a}

-- The invariant relating a state of the event-driven system to the continued lines.
structure Inv (n : ℕ) (S : State) : Prop where
  time_nonneg : 0 ≤ S.time
  born_le : S.born ≤ n
  born_time : ∀ i, 1 ≤ i → i ≤ S.born → t i ≤ S.time
  next_birth : S.born < n → S.time ≤ t (S.born + 1)
  dead_le : ∀ j ∈ S.dead, j ≤ S.born
  alive_height : ∀ i, S.Alive i →
    S.height i = (line t a i).eval S.time - env (line t a) S.born S.time + 1
  alive_slope : ∀ i, S.Alive i → S.slope i = (line t a i).b - envSlope (line t a) S.born S.time
  alive_pos : ∀ i, S.Alive i → 0 < S.height i ∨ (S.height i = 0 ∧ 0 < S.slope i)
  alive_zero : ∀ i, S.Alive i → S.height i = 0 → i = S.born ∧ 1 ≤ i ∧ t i = S.time
  dead_dom : ∀ j ∈ S.dead, ∃ k ≤ S.born, ∀ u, S.time ≤ u →
    (line t a j).eval u + 1 ≤ (line t a k).eval u
  other : ∀ i, ¬S.Alive i → S.height i = 0 ∧ S.slope i = 0

namespace Inv

variable {n : ℕ} {S : State} (hI : Inv (t := t) (a := a) n S)
include hI

private theorem alive_of_top {r : ℕ} (hr : r ≤ S.born)
    (e : (line t a r).eval S.time = env (line t a) S.born S.time) : S.Alive r := by
  refine ⟨hr, fun hd => ?_⟩
  obtain ⟨k, hk, hdom⟩ := hI.dead_dom r hd
  have := hdom S.time le_rfl
  have := eval_le_env (line t a) hk S.time
  linarith

-- Before the next event, the envelope of the born lines is the steepest top line.
theorem env_eq_top {r : ℕ} (hr : r ≤ S.born)
    (e1 : (line t a r).eval S.time = env (line t a) S.born S.time)
    (e2 : (line t a r).b = envSlope (line t a) S.born S.time) {s : ℝ} (hs : S.time ≤ s)
    (hcand : ∀ i, S.Alive i → 0 < S.slope i → s ≤ S.time + (1 - S.height i) / S.slope i) :
    env (line t a) S.born s = (line t a r).eval s := by
  refine le_antisymm (env_le_of_forall_or_lt _ fun j hj => ?_) (eval_le_env _ hr s)
  by_cases hd : j ∈ S.dead
  · obtain ⟨k, hk, hdom⟩ := hI.dead_dom j hd
    exact Or.inr ⟨k, hk, by linarith [hdom s hs]⟩
  · left
    have hal : S.Alive j := ⟨hj, hd⟩
    have hh := hI.alive_height j hal
    have hv := hI.alive_slope j hal
    rw [← e1] at hh
    rw [← e2] at hv
    have key := Line.eval_sub_eval (line t a j) (line t a r) S.time s
    have hle := eval_le_env (line t a) hj S.time
    rw [← e1] at hle
    rcases le_or_gt (S.slope j) 0 with hneg | hpos
    · have : ((line t a j).b - (line t a r).b) * (s - S.time) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    · have hc := hcand j hal hpos
      have h1 : (s - S.time) * S.slope j ≤ 1 - S.height j := by
        have := (le_div_iff₀ hpos).1 (by linarith : s - S.time ≤ (1 - S.height j) / S.slope j)
        linarith
      rw [hv] at h1
      rw [hh] at h1
      nlinarith

end Inv

/-! ### Later lines start below the envelope -/

section Below

variable {n : ℕ}

-- A line lies below the envelope of the earlier lines up to its birth time.
theorem eval_succ_lt_env {k : ℕ} (ha : 0 < a (k + 1)) {s : ℝ} (hs : s ≤ t (k + 1)) :
    (line t a (k + 1)).eval s < env (line t a) k s := by
  obtain ⟨r, hr, e1, e2⟩ := exists_top (line t a) k (t (k + 1))
  have h := eval_le_env (line t a) hr s
  have hr' : (line t a r).eval s = env (line t a) k (t (k + 1)) -
      (line t a r).b * (t (k + 1) - s) := by
    rw [← e1]; unfold Line.eval; ring
  have : (line t a (k + 1)).eval s = env (line t a) k (t (k + 1)) - 1 -
      (envSlope (line t a) k (t (k + 1)) + a (k + 1)) * (t (k + 1) - s) := by
    rw [line_succ]; unfold Line.eval; ring
  rw [this]
  rw [hr', e2] at h
  nlinarith [mul_nonneg ha.le (sub_nonneg.2 hs)]

-- Up to the next birth time, the later lines do not change the envelope.
theorem env_eq_of_le (ht : IsOrderedInput n t a) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) {s : ℝ}
    (hs : k < n → s ≤ t (k + 1)) : env (line t a) m s = env (line t a) k s := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hm' : m + 1 ≤ n := hm
    have hs' : s ≤ t (m + 1) := by
      have h1 := hs (by omega)
      rcases (show k + 1 ≤ m + 1 by omega).lt_or_eq with h | h
      · exact h1.trans (ht.2.1 _ _ (by omega) h hm').le
      · rw [← h]; exact h1
    have hlt := eval_succ_lt_env (ht.2.2 _ (by omega) hm') hs'
    rw [env_succ, max_eq_left hlt.le, ih (by omega)]

end Below

/-! ### Heights on a segment -/

section Segment

variable {n : ℕ}

-- The envelope of `ℓ_0` alone.
theorem env_zero (ℓ : ℕ → Line) (s : ℝ) : env ℓ 0 s = (ℓ 0).eval s := by
  simp [env]

-- The right slope of the envelope of `ℓ_0` alone.
theorem envSlope_zero (ℓ : ℕ → Line) (s : ℝ) : envSlope ℓ 0 s = (ℓ 0).b := by
  have h : tops ℓ 0 s = {0} := by
    ext j
    simp only [tops, env_zero, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · intro h; omega
    · rintro rfl; exact ⟨by omega, rfl⟩
  simp only [envSlope, h, sup'_singleton]

private theorem inv_init (ht : IsOrderedInput n t a) : Inv (t := t) (a := a) n initState := by
  have hA : ∀ i, initState.Alive i ↔ i = 0 := fun i => by
    simp [State.Alive, initState]
  refine ⟨le_rfl, Nat.zero_le _, fun i h1 h2 => by simp [initState] at h2; omega,
    fun h => ht.1 h, fun j hj => by simp [initState] at hj, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi h0 => ?_, fun j hj => by simp [initState] at hj, fun i hi => ?_⟩
  · obtain rfl := (hA i).1 hi
    simp [initState, env_zero, line_zero, Line.eval]
  · obtain rfl := (hA i).1 hi
    simp [initState, envSlope_zero, line_zero]
  · obtain rfl := (hA i).1 hi
    left; simp [initState]
  · obtain rfl := (hA i).1 hi
    simp [initState] at h0
  · have : i ≠ 0 := fun h => hi ((hA i).2 h)
    simp [initState, this]

-- A line starts one below the envelope of the earlier lines.
theorem eval_succ_start (k : ℕ) :
    (line t a (k + 1)).eval (t (k + 1)) = env (line t a) k (t (k + 1)) - 1 := by
  rw [line_succ]; simp [Line.eval]

-- On a segment that ends before every candidate event and the next birth, the heights of the
-- continued lines are the linearly moved heights of the state.
private theorem Inv.clHeight_eq_moved (ht : IsOrderedInput n t a) {S : State}
    (hI : Inv (t := t) (a := a) n S) {s : ℝ} (hs : S.time ≤ s)
    (hbirth : S.born < n → s ≤ t (S.born + 1))
    (hcand1 : ∀ i, S.Alive i → 0 < S.slope i → s ≤ S.time + (1 - S.height i) / S.slope i)
    (hcand0 : ∀ i, S.Alive i → S.slope i < 0 → s ≤ S.time + S.height i / -S.slope i)
    {i : ℕ} (hi : i ≤ n) : clHeight t a n i s = movedHeight S s i := by
  obtain ⟨r, hr, e1, e2⟩ := exists_top (line t a) S.born S.time
  have hEn : env (line t a) n s = env (line t a) S.born s :=
    env_eq_of_le ht hI.born_le le_rfl hbirth
  have hEr := hI.env_eq_top hr e1 e2 hs hcand1
  unfold clHeight movedHeight
  by_cases hal : S.Alive i
  · rw [ite_eq_left hal]
    have hb : birth t i ≤ s := by
      unfold birth
      split_ifs with h0
      · exact hI.time_nonneg.trans hs
      · exact (hI.born_time i (by omega) hal.1).trans hs
    rw [ite_eq_right (not_lt.2 hb), hEn, hEr]
    have hh := hI.alive_height i hal
    have hv := hI.alive_slope i hal
    rw [← e1] at hh
    rw [← e2] at hv
    have key : (line t a i).eval s - (line t a r).eval s + 1 =
        S.height i + S.slope i * (s - S.time) := by
      rw [hh, hv, Line.eval_sub_eval (line t a i) (line t a r) S.time s]; ring
    rw [key]
    refine max_eq_right ?_
    rcases le_or_gt 0 (S.slope i) with hpos | hneg
    · have : 0 ≤ S.height i := by
        rcases hI.alive_pos i hal with h | h
        · exact h.le
        · exact h.1.ge
      nlinarith [mul_nonneg hpos (sub_nonneg.2 hs)]
    · have hc := hcand0 i hal hneg
      have : (s - S.time) * -S.slope i ≤ S.height i := by
        have := (le_div_iff₀ (neg_pos.2 hneg)).1
          (by linarith : s - S.time ≤ S.height i / -S.slope i)
        linarith
      nlinarith
  · rw [ite_eq_right hal, (hI.other i hal).1]
    split_ifs with hlt
    · rfl
    · refine max_eq_left ?_
      by_cases hd : i ∈ S.dead
      · obtain ⟨k, hk, hdom⟩ := hI.dead_dom i hd
        have := eval_le_env (line t a) hk s
        rw [hEn]; linarith [hdom s hs]
      · have hgt : S.born < i := by
          by_contra h; exact hal ⟨by omega, hd⟩
        have hi1 : i ≠ 0 := by omega
        have hti : t i ≤ s := by simpa [birth, hi1] using hlt
        have hs' := hbirth (by omega)
        obtain rfl : i = S.born + 1 := by
          by_contra hne
          have := ht.2.1 (S.born + 1) i (by omega) (by omega) hi
          linarith
        have hseq : s = t (S.born + 1) := le_antisymm hs' hti
        rw [hseq, eval_succ_start, ← hseq, hEn]
        linarith

end Segment

/-! ### The next event -/

section Next

variable {n : ℕ}

-- The candidate event times.
theorem mem_candidates {S : State} {c : ℝ} : c ∈ candidates n t S ↔
    (S.born < n ∧ c = max S.time (t (S.born + 1))) ∨
    (∃ i, S.Alive i ∧ 0 < S.slope i ∧ c = S.time + (1 - S.height i) / S.slope i) ∨
    (∃ i, S.Alive i ∧ S.slope i < 0 ∧ c = S.time + S.height i / -S.slope i) := by
  simp only [candidates, State.aliveSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ((h | ⟨i, ⟨⟨-, hi⟩, hp⟩, rfl⟩) | ⟨i, ⟨⟨-, hi⟩, hp⟩, rfl⟩)
    · split_ifs at h with hb
      · exact Or.inl ⟨hb, by simpa using h⟩
      · simp at h
    · exact Or.inr (Or.inl ⟨i, hi, hp, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, hp, rfl⟩)
  · rintro (⟨hb, rfl⟩ | ⟨i, hi, hp, rfl⟩ | ⟨i, hi, hp, rfl⟩)
    · left; left; simp [hb]
    · left; right; exact ⟨i, ⟨⟨by have := hi.1; omega, hi⟩, hp⟩, rfl⟩
    · right; exact ⟨i, ⟨⟨by have := hi.1; omega, hi⟩, hp⟩, rfl⟩

-- The next event time is a candidate and at most every candidate.
theorem nextTime_spec {S : State} {τ' : ℝ} (h : nextTime n t S = some τ') :
    τ' ∈ candidates n t S ∧ ∀ c ∈ candidates n t S, τ' ≤ c := by
  unfold nextTime at h
  split_ifs at h with hne
  obtain rfl := Option.some.inj h
  exact ⟨min'_mem _ _, fun c hc => min'_le _ _ hc⟩

private theorem nextTime_eq_none {S : State} (h : nextTime n t S = none) :
    candidates n t S = ∅ := by
  unfold nextTime at h
  split_ifs at h with hne
  exact not_nonempty_iff_eq_empty.1 hne

namespace Inv

variable {S : State} (hI : Inv (t := t) (a := a) n S)
include hI

private theorem height_le_one {i : ℕ} (hi : S.Alive i) : S.height i ≤ 1 := by
  rw [hI.alive_height i hi]
  linarith [eval_le_env (line t a) hi.1 S.time]

private theorem height_nonneg {i : ℕ} (hi : S.Alive i) : 0 ≤ S.height i := by
  rcases hI.alive_pos i hi with h | h
  · exact h.le
  · exact h.1.ge

private theorem slope_nonpos_of_height_eq_one {i : ℕ} (hi : S.Alive i) (h1 : S.height i = 1) :
    S.slope i ≤ 0 := by
  have he : (line t a i).eval S.time = env (line t a) S.born S.time := by
    have := hI.alive_height i hi; linarith
  rw [hI.alive_slope i hi]
  linarith [b_le_envSlope (line t a) hi.1 he]

-- Under the invariant, the candidates are not before the state's time.
theorem time_le_of_mem {c : ℝ} (hc : c ∈ candidates n t S) : S.time ≤ c := by
  rcases mem_candidates.1 hc with ⟨-, rfl⟩ | ⟨i, hi, hp, rfl⟩ | ⟨i, hi, hp, rfl⟩
  · exact le_max_left _ _
  · have := hI.height_le_one hi
    have : 0 ≤ (1 - S.height i) / S.slope i := div_nonneg (by linarith) hp.le
    linarith
  · have := hI.height_nonneg hi
    have : 0 ≤ S.height i / -S.slope i := div_nonneg this (by linarith)
    linarith

-- At the next event, an alive trajectory at height `0` has a negative slope: it dies there.
private theorem slope_neg_of_moved_eq_zero (ht : IsOrderedInput n t a) {τ' : ℝ}
    (hτ : nextTime n t S = some τ') {i : ℕ} (hi : S.Alive i) (h0 : movedHeight S τ' i = 0) :
    S.slope i < 0 := by
  obtain ⟨hmem, -⟩ := nextTime_spec hτ
  have hle := hI.time_le_of_mem hmem
  rw [movedHeight, ite_eq_left hi] at h0
  by_contra hneg
  push Not at hneg
  have hh := hI.height_nonneg hi
  have hh0 : S.height i = 0 := by nlinarith [mul_nonneg hneg (sub_nonneg.2 hle)]
  have hv : 0 < S.slope i := by
    rcases hI.alive_pos i hi with h | h
    · linarith
    · exact h.2
  have hττ : τ' = S.time := by
    have : S.slope i * (τ' - S.time) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  obtain ⟨hib, hi1, hti⟩ := hI.alive_zero i hi hh0
  rcases mem_candidates.1 hmem with ⟨hb, hc⟩ | ⟨j, hj, hp, hc⟩ | ⟨j, hj, hp, hc⟩
  · have h1 : t (S.born + 1) ≤ S.time := by
      have := le_max_right S.time (t (S.born + 1)); linarith
    have := ht.2.1 i (S.born + 1) hi1 (by omega) (by omega)
    linarith
  · have h1 := hI.height_le_one hj
    have : (1 - S.height j) / S.slope j = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h | h
    · have := hI.slope_nonpos_of_height_eq_one hj (by linarith); linarith
    · linarith
  · have : S.height j / -S.slope j = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h | h
    · rcases hI.alive_pos j hj with h' | h'
      · linarith
      · linarith [h'.2]
    · linarith

end Inv

end Next

/-! ### The tops at the next event -/

section Tops

variable {n : ℕ}

private theorem env_succ_of_lt (ℓ : ℕ → Line) {k : ℕ} {s : ℝ} (h : (ℓ (k + 1)).eval s < env ℓ k s) :
    env ℓ (k + 1) s = env ℓ k s := by
  rw [env_succ, max_eq_left h.le]

-- A line below the envelope does not change its top lines.
theorem tops_succ_of_lt (ℓ : ℕ → Line) {k : ℕ} {s : ℝ} (h : (ℓ (k + 1)).eval s < env ℓ k s) :
    tops ℓ (k + 1) s = tops ℓ k s := by
  ext j
  simp only [tops, Finset.mem_filter, Finset.mem_range, env_succ_of_lt ℓ h]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
    · exact h1
    · exact absurd h2 h.ne
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

-- A line below the envelope does not change its right slope.
theorem envSlope_succ_of_lt (ℓ : ℕ → Line) {k : ℕ} {s : ℝ}
    (h : (ℓ (k + 1)).eval s < env ℓ k s) : envSlope ℓ (k + 1) s = envSlope ℓ k s := by
  unfold envSlope
  exact Finset.sup'_congr _ (tops_succ_of_lt ℓ h) fun _ _ => rfl

namespace Inv

variable {S : State} (hI : Inv (t := t) (a := a) n S)
include hI

-- The moved height of an alive trajectory, in terms of its line and the top line `ℓ_r`.
private theorem moved_eq {r : ℕ}
    (e1 : (line t a r).eval S.time = env (line t a) S.born S.time)
    (e2 : (line t a r).b = envSlope (line t a) S.born S.time) {j : ℕ} (hj : S.Alive j) (s : ℝ) :
    movedHeight S s j = (line t a j).eval s - (line t a r).eval s + 1 := by
  rw [movedHeight, ite_eq_left hj, hI.alive_height j hj, hI.alive_slope j hj, ← e1, ← e2,
    Line.eval_sub_eval (line t a j) (line t a r) S.time s]
  ring

-- Under the invariant, the top lines at the next event are the alive indices at height `1`.
theorem tops_eq_topSet {r : ℕ}
    (e1 : (line t a r).eval S.time = env (line t a) S.born S.time)
    (e2 : (line t a r).b = envSlope (line t a) S.born S.time) {s : ℝ} (hs : S.time ≤ s)
    (hEr : env (line t a) S.born s = (line t a r).eval s) :
    tops (line t a) S.born s = topSet S s := by
  ext j
  simp only [tops, topSet, State.aliveSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, he⟩
    have hal : S.Alive j := by
      refine ⟨by omega, fun hd => ?_⟩
      obtain ⟨k, hk, hdom⟩ := hI.dead_dom j hd
      have := hdom s hs
      have := eval_le_env (line t a) hk s
      linarith
    refine ⟨⟨hj, hal⟩, ?_⟩
    rw [hI.moved_eq e1 e2 hal, ← hEr, he]; ring
  · rintro ⟨⟨hj, hal⟩, hx⟩
    refine ⟨hj, ?_⟩
    rw [hI.moved_eq e1 e2 hal] at hx
    rw [hEr]; linarith

end Inv

end Tops

/-! ### The invariant is preserved by a step -/

section Preserve

variable {n : ℕ}

private theorem Inv.step_inv (ht : IsOrderedInput n t a) {S : State}
    (hI : Inv (t := t) (a := a) n S)
    {τ' : ℝ} (hτ : nextTime n t S = some τ') : Inv (t := t) (a := a) n (step n t a S τ') := by
  obtain ⟨hmem, hmin⟩ := nextTime_spec hτ
  have hle := hI.time_le_of_mem hmem
  have hb' : S.born < n → τ' ≤ t (S.born + 1) := fun hb =>
    (hmin _ (mem_candidates.2 (Or.inl ⟨hb, rfl⟩))).trans (max_le (hI.next_birth hb) le_rfl)
  have hc1 : ∀ i, S.Alive i → 0 < S.slope i → τ' ≤ S.time + (1 - S.height i) / S.slope i :=
    fun i hi hp => hmin _ (mem_candidates.2 (Or.inr (Or.inl ⟨i, hi, hp, rfl⟩)))
  have hc0 : ∀ i, S.Alive i → S.slope i < 0 → τ' ≤ S.time + S.height i / -S.slope i :=
    fun i hi hp => hmin _ (mem_candidates.2 (Or.inr (Or.inr ⟨i, hi, hp, rfl⟩)))
  obtain ⟨r, hr, e1, e2⟩ := exists_top (line t a) S.born S.time
  have hEr := hI.env_eq_top hr e1 e2 hle hc1
  have htops := hI.tops_eq_topSet e1 e2 hle hEr
  have hmv : ∀ {j : ℕ}, S.Alive j → ∀ s, movedHeight S s j =
      (line t a j).eval s - (line t a r).eval s + 1 := fun hj s => hI.moved_eq e1 e2 hj s
  have hmvle : ∀ j, S.Alive j → movedHeight S τ' j ≤ 1 := fun j hj => by
    rw [hmv hj, ← hEr]; linarith [eval_le_env (line t a) hj.1 τ']
  have hmvpos : ∀ j, S.Alive j → j ∉ dies S τ' → 0 < movedHeight S τ' j := fun j hj hd => by
    have hnn : 0 ≤ movedHeight S τ' j := by
      rw [movedHeight, ite_eq_left hj]
      rcases le_or_gt 0 (S.slope j) with hp | hn
      · nlinarith [hI.height_nonneg hj, mul_nonneg hp (sub_nonneg.2 hle)]
      · have hc := hc0 j hj hn
        have : (τ' - S.time) * -S.slope j ≤ S.height j := by
          have := (le_div_iff₀ (neg_pos.2 hn)).1
            (by linarith : τ' - S.time ≤ S.height j / -S.slope j)
          linarith
        nlinarith
    rcases hnn.lt_or_eq with h | h
    · exact h
    · exact absurd (mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 (by have := hj.1; omega), hj⟩,
        hI.slope_neg_of_moved_eq_zero ht hτ hj h.symm, h.symm⟩) hd
  -- the birth
  have hBt : IsBirthAt n t S τ' → t (S.born + 1) = τ' := fun hB => by
    rw [← hB.2, max_eq_right (hI.next_birth hB.1)]
  have hnewlt : IsBirthAt n t S τ' →
      (line t a (S.born + 1)).eval τ' < env (line t a) S.born τ' := fun hB => by
    rw [← hBt hB, eval_succ_start]; linarith
  have hE' : env (line t a) (if IsBirthAt n t S τ' then S.born + 1 else S.born) τ' =
      env (line t a) S.born τ' := by
    split_ifs with hB
    · exact env_succ_of_lt _ (hnewlt hB)
    · rfl
  have hSl' : envSlope (line t a) (if IsBirthAt n t S τ' then S.born + 1 else S.born) τ' =
      envSlope (line t a) S.born τ' := by
    split_ifs with hB
    · exact envSlope_succ_of_lt _ (hnewlt hB)
    · rfl
  -- the new top slope
  have hrT : r ∈ topSet S τ' := by
    rw [← htops]; exact mem_filter.2 ⟨mem_range.2 (by omega), hEr.symm⟩
  have hslT : ∀ j ∈ topSet S τ', S.slope j = (line t a j).b - (line t a r).b := fun j hj => by
    rw [hI.alive_slope j (mem_filter.1 (mem_filter.1 hj).1).2, ← e2]
  have hEnvSlope : envSlope (line t a) S.born τ' =
      (topSet S τ').sup' ⟨r, hrT⟩ fun j => (line t a j).b := by
    unfold envSlope; exact Finset.sup'_congr _ htops fun _ _ => rfl
  have hvstar : vstar S τ' = envSlope (line t a) S.born τ' - (line t a r).b := by
    rw [vstar, dite_eq_left_of_eq_true (eq_true ⟨r, hrT⟩), hEnvSlope]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j hj => ?_
      rw [hslT j hj]; linarith [Finset.le_sup' (fun j => (line t a j).b) hj]
    · obtain ⟨j, hj, e⟩ := exists_mem_eq_sup' ⟨r, hrT⟩ fun j => (line t a j).b
      rw [e]
      have := Finset.le_sup' S.slope hj
      rw [hslT j hj] at this
      linarith
  have hnochange : ¬IsChangeAt S τ' → envSlope (line t a) S.born τ' = (line t a r).b := by
    intro hnc
    apply le_antisymm
    · rw [hEnvSlope]
      refine Finset.sup'_le _ _ fun j hj => ?_
      by_contra hgt
      push Not at hgt
      exact hnc ⟨j, (mem_filter.1 hj).1, by rw [hslT j hj]; linarith, (mem_filter.1 hj).2⟩
    · exact b_le_envSlope _ hr hEr.symm
  -- the fields of the new state
  have hT : (step n t a S τ').time = τ' := rfl
  have hBo : (step n t a S τ').born = if IsBirthAt n t S τ' then S.born + 1 else S.born := rfl
  have hD : (step n t a S τ').dead = S.dead ∪ dies S τ' := rfl
  have hH : ∀ i, (step n t a S τ').height i =
      if IsBirthAt n t S τ' ∧ i = S.born + 1 then 0 else movedHeight S τ' i := fun _ => rfl
  have hV : ∀ i, (step n t a S τ').slope i =
      if IsBirthAt n t S τ' ∧ i = S.born + 1 then a i
      else if i ∈ dies S τ' then 0
      else if IsChangeAt S τ' ∧ S.Alive i ∧ 0 < movedHeight S τ' i ∧ movedHeight S τ' i ≤ 1 then
        S.slope i - vstar S τ'
      else S.slope i := fun _ => rfl
  have hdiesA : ∀ j ∈ dies S τ', S.Alive j := fun j hj => (mem_filter.1 (mem_filter.1 hj).1).2
  -- an alive trajectory of the new state is the newborn or an old alive one that does not die
  have hcases : ∀ i, (step n t a S τ').Alive i →
      (IsBirthAt n t S τ' ∧ i = S.born + 1) ∨
        (¬(IsBirthAt n t S τ' ∧ i = S.born + 1) ∧ S.Alive i ∧ i ∉ dies S τ') := by
    intro i ⟨hib, hid⟩
    rw [hD, Finset.mem_union, not_or] at hid
    by_cases hN : IsBirthAt n t S τ' ∧ i = S.born + 1
    · exact Or.inl hN
    · refine Or.inr ⟨hN, ⟨?_, hid.1⟩, hid.2⟩
      rw [hBo] at hib
      split_ifs at hib with hB
      · rcases Nat.lt_or_eq_of_le hib with h | h
        · omega
        · exact absurd ⟨hB, h⟩ hN
      · exact hib
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hI.time_nonneg.trans hle
  · rw [hBo]; split_ifs with hB
    · exact hB.1
    · exact hI.born_le
  · intro i h1 h2
    rw [hT]
    rw [hBo] at h2
    split_ifs at h2 with hB
    · rcases Nat.lt_or_eq_of_le h2 with h | h
      · exact (hI.born_time i h1 (by omega)).trans hle
      · rw [h, hBt hB]
    · exact (hI.born_time i h1 h2).trans hle
  · intro hlt
    rw [hT]
    rw [hBo] at hlt ⊢
    split_ifs at hlt ⊢ with hB
    · rw [← hBt hB]
      exact (ht.2.1 _ _ (by omega) (by omega) (by omega)).le
    · exact hb' hlt
  · intro j hj
    rw [hD, Finset.mem_union] at hj
    have : j ≤ S.born := by
      rcases hj with hj | hj
      · exact hI.dead_le j hj
      · exact (hdiesA j hj).1
    rw [hBo]; split_ifs <;> omega
  · intro i hi
    rw [hH, hT, hBo, hE']
    rcases hcases i hi with hN | ⟨hN, hal, hnd⟩
    · rw [ite_eq_left hN, hN.2, ← hBt hN.1, eval_succ_start]; ring
    · rw [ite_eq_right hN, hmv hal, hEr]
  · intro i hi
    rw [hV, hT, hBo, hSl']
    rcases hcases i hi with hN | ⟨hN, hal, hnd⟩
    · rw [ite_eq_left hN, hN.2, line_succ, hBt hN.1]; ring
    · rw [ite_eq_right hN, ite_eq_right hnd]
      by_cases hch : IsChangeAt S τ'
      · rw [ite_eq_left ⟨hch, hal, hmvpos i hal hnd, hmvle i hal⟩, hvstar, hI.alive_slope i hal,
          ← e2]
        ring
      · rw [ite_eq_right (fun h => hch h.1), hI.alive_slope i hal, hnochange hch, e2]
  · intro i hi
    rcases hcases i hi with hN | ⟨hN, hal, hnd⟩
    · right
      rw [hH, hV, ite_eq_left hN, ite_eq_left hN]
      exact ⟨rfl, ht.2.2 i (by omega) (by rw [hN.2]; exact hN.1.1)⟩
    · left
      rw [hH, ite_eq_right hN]
      exact hmvpos i hal hnd
  · intro i hi h0
    rcases hcases i hi with hN | ⟨hN, hal, hnd⟩
    · rw [hBo, ite_eq_left hN.1, hT, hN.2, hBt hN.1]
      exact ⟨rfl, by omega, rfl⟩
    · rw [hH, ite_eq_right hN] at h0
      exact absurd h0 (hmvpos i hal hnd).ne'
  · intro j hj
    rw [hD, Finset.mem_union] at hj
    rw [hT]
    have hbb : S.born ≤ (step n t a S τ').born := by rw [hBo]; split_ifs <;> omega
    rcases hj with hj | hj
    · obtain ⟨k, hk, hdom⟩ := hI.dead_dom j hj
      exact ⟨k, hk.trans hbb, fun u hu => hdom u (hle.trans hu)⟩
    · obtain ⟨-, hneg, hx0⟩ := mem_filter.1 hj
      have hal := hdiesA j hj
      obtain ⟨r', hr', e1', e2'⟩ := exists_top (line t a) S.born τ'
      refine ⟨r', hr'.trans hbb, fun u hu => ?_⟩
      have h1 : (line t a j).eval τ' + 1 = (line t a r').eval τ' := by
        rw [e1', hEr]; have := hmv hal τ'; linarith
      have h2 : (line t a j).b < (line t a r').b := by
        have := hI.alive_slope j hal
        rw [← e2] at this
        have hrr : (line t a r).b ≤ envSlope (line t a) S.born τ' := b_le_envSlope _ hr hEr.symm
        rw [e2']; linarith
      have := Line.eval_sub_eval (line t a j) (line t a r') τ' u
      nlinarith [mul_le_mul_of_nonneg_right h2.le (sub_nonneg.2 hu)]
  · intro i hi
    have hNi : ¬(IsBirthAt n t S τ' ∧ i = S.born + 1) := by
      rintro ⟨hB, rfl⟩
      refine hi ⟨by rw [hBo, ite_eq_left hB], fun hd => ?_⟩
      rw [hD, Finset.mem_union] at hd
      rcases hd with hd | hd
      · have := hI.dead_le _ hd; omega
      · have := (hdiesA _ hd).1; omega
    by_cases hd : i ∈ dies S τ'
    · rw [hH, hV, ite_eq_right hNi, ite_eq_right hNi, ite_eq_left hd]
      exact ⟨(mem_filter.1 hd).2.2, rfl⟩
    · have hnal : ¬S.Alive i := by
        intro hal
        refine hi ⟨?_, ?_⟩
        · rw [hBo]; split_ifs <;> have := hal.1 <;> omega
        · rw [hD, Finset.mem_union, not_or]; exact ⟨hal.2, hd⟩
      rw [hH, hV, ite_eq_right hNi, ite_eq_right hNi, ite_eq_right hd,
        ite_eq_right (fun h => hnal h.2.1), movedHeight,
        ite_eq_right hnal]
      exact hI.other i hnal

end Preserve

/-! ### Termination -/

section Termination

variable {n : ℕ}

-- The potential `3 · #unborn + #alive + #(alive with positive slope)` of a state.
private noncomputable def potential (n : ℕ) (S : State) : ℕ :=
  3 * (n - S.born) + S.aliveSet.card + (S.aliveSet.filter fun i => 0 < S.slope i).card

-- The alive trajectories reaching `1` from below at `τ'`.
private noncomputable def triggers (S : State) (τ' : ℝ) : Finset ℕ :=
  S.aliveSet.filter fun i => 0 < S.slope i ∧ movedHeight S τ' i = 1

private theorem potential_step_lt {S : State} {τ' : ℝ} (hτ : nextTime n t S = some τ') :
    potential n (step n t a S τ') < potential n S := by
  classical
  obtain ⟨hmem, -⟩ := nextTime_spec hτ
  set B := IsBirthAt n t S τ'
  set A := S.aliveSet
  set P := A.filter fun i => 0 < S.slope i
  set Dd := dies S τ'
  set Tr := triggers S τ'
  set S' := step n t a S τ'
  have hDA : Dd ⊆ A := Finset.filter_subset _ _
  have hTP : Tr ⊆ P := fun i hi => by
    obtain ⟨hiA, hp, -⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨hiA, hp⟩
  have hnew : ∀ i, (B ∧ i = S.born + 1) → i ∉ A := by
    rintro i ⟨-, rfl⟩ hi
    have := (Finset.mem_filter.1 hi).2.1; omega
  -- alive after the step
  have hA' : S'.aliveSet ⊆ (A \ Dd) ∪ (if B then {S.born + 1} else ∅) := by
    intro i hi
    obtain ⟨-, hib, hid⟩ := Finset.mem_filter.1 hi
    have hid' : i ∉ S.dead ∧ i ∉ Dd := by
      have : i ∉ S.dead ∪ Dd := hid
      rwa [Finset.mem_union, not_or] at this
    by_cases hle : i ≤ S.born
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hle, hid'.1⟩, hid'.2⟩)
    · have hb : S'.born = if B then S.born + 1 else S.born := rfl
      rw [hb] at hib
      split_ifs at hib with hB
      · refine Finset.mem_union_right _ ?_
        rw [ite_eq_left hB]; exact Finset.mem_singleton.2 (by omega)
      · omega
  -- alive with positive slope after the step
  have hvT : ∀ i ∈ Tr, S.slope i ≤ vstar S τ' := by
    intro i hi
    obtain ⟨hiA, -, hx⟩ := Finset.mem_filter.1 hi
    have hiT : i ∈ topSet S τ' := Finset.mem_filter.2 ⟨hiA, hx⟩
    rw [vstar, dite_eq_left_of_eq_true (eq_true ⟨i, hiT⟩)]
    exact Finset.le_sup' S.slope hiT
  have hP' : S'.aliveSet.filter (fun i => 0 < S'.slope i) ⊆
      (P \ Tr) ∪ (if B then {S.born + 1} else ∅) := by
    intro i hi
    obtain ⟨hiA', hpos⟩ := Finset.mem_filter.1 hi
    by_cases hN : B ∧ i = S.born + 1
    · refine Finset.mem_union_right _ ?_
      rw [ite_eq_left hN.1]; exact Finset.mem_singleton.2 hN.2
    · have hiA := hA' hiA'
      rcases Finset.mem_union.1 hiA with hiA | hiA
      · obtain ⟨hiA, hiD⟩ := Finset.mem_sdiff.1 hiA
        have hsl : S'.slope i = if IsChangeAt S τ' ∧ S.Alive i ∧ 0 < movedHeight S τ' i ∧
            movedHeight S τ' i ≤ 1 then S.slope i - vstar S τ' else S.slope i := by
          change (if B ∧ i = S.born + 1 then a i else if i ∈ Dd then 0 else _) = _
          rw [ite_eq_right hN, ite_eq_right hiD]
        rw [hsl] at hpos
        refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hiA, ?_⟩, ?_⟩)
        · split_ifs at hpos with hc
          · obtain ⟨j, hjA, hjp, hjx⟩ := hc.1
            have : 0 < vstar S τ' :=
              lt_of_lt_of_le hjp (hvT j (Finset.mem_filter.2 ⟨hjA, hjp, hjx⟩))
            linarith
          · exact hpos
        · intro hiT
          obtain ⟨-, hp, hx⟩ := Finset.mem_filter.1 hiT
          rw [ite_eq_left ⟨⟨i, hiA, hp, hx⟩, (Finset.mem_filter.1 hiA).2, by rw [hx]; norm_num,
            hx.le⟩] at hpos
          linarith [hvT i hiT]
      · split_ifs at hiA with hB
        · exact absurd ⟨hB, Finset.mem_singleton.1 hiA⟩ hN
        · simp at hiA
  -- at least one event happens
  have hone : 1 ≤ (if B then 1 else 0) + Dd.card + Tr.card := by
    rcases mem_candidates.1 hmem with ⟨hb, rfl⟩ | ⟨i, hi, hp, rfl⟩ | ⟨i, hi, hp, rfl⟩
    · have : B := ⟨hb, rfl⟩
      rw [ite_eq_left this]; omega
    · have hiT : i ∈ Tr := Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by have := hi.1; omega), hi⟩, hp, by
          rw [movedHeight, ite_eq_left hi]; field_simp [hp.ne']; ring⟩
      have := Finset.card_pos.2 ⟨i, hiT⟩; omega
    · have hiD : i ∈ Dd := Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by have := hi.1; omega), hi⟩, hp, by
          rw [movedHeight, ite_eq_left hi]; field_simp [hp.ne]; ring⟩
      have := Finset.card_pos.2 ⟨i, hiD⟩; omega
  -- the counts
  have hcA := (Finset.card_le_card hA').trans (Finset.card_union_le _ _)
  have hcP := (Finset.card_le_card hP').trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff_of_subset hDA] at hcA
  rw [Finset.card_sdiff_of_subset hTP] at hcP
  have hDc := Finset.card_le_card hDA
  have hTc := Finset.card_le_card hTP
  have hb : S'.born = if B then S.born + 1 else S.born := rfl
  unfold potential
  change 3 * (n - S'.born) + S'.aliveSet.card + (S'.aliveSet.filter fun i => 0 < S'.slope i).card <
    3 * (n - S.born) + A.card + P.card
  rw [hb]
  split_ifs at hcA hcP hone ⊢ with hB
  · simp only [Finset.card_singleton] at hcA hcP
    have := hB.1
    omega
  · simp only [Finset.card_empty] at hcA hcP
    omega

end Termination

/-! ### The heights of the simulation are the continued-lines heights -/

section Heights

variable {n : ℕ}

-- The run starts at the initial state.
theorem state_zero : state n t a 0 = initState := rfl

-- Each step of the run.
theorem state_succ (m : ℕ) : state n t a (m + 1) = advance n t a (state n t a m) := by
  simp only [state, Function.iterate_succ_apply']

-- Every state of the run satisfies the invariant.
theorem inv_state (ht : IsOrderedInput n t a) (m : ℕ) :
    Inv (t := t) (a := a) n (state n t a m) := by
  induction m with
  | zero => exact inv_init ht
  | succ m ih =>
    rw [state_succ, advance]
    split
    · next τ' hτ => exact ih.step_inv ht hτ
    · exact ih

private theorem potential_init : potential n initState = 3 * n + 1 := by
  have h1 : initState.aliveSet = {0} := by
    ext i; simp [State.aliveSet, State.Alive, initState]
  have h2 : (initState.aliveSet.filter fun i => 0 < initState.slope i) = ∅ := by
    rw [h1]; simp [initState]
  unfold potential
  rw [h2, h1]
  simp [initState]

-- With no event left, a step changes nothing.
theorem advance_eq_self {S : State} (h : nextTime n t S = none) : advance n t a S = S := by
  rw [advance, h]

-- With an event left, a step goes to it.
theorem advance_of_some {S : State} {τ' : ℝ} (h : nextTime n t S = some τ') :
    advance n t a S = step n t a S τ' := by
  rw [advance, h]

-- After `3 n + 2` steps no event is left.
theorem nextTime_state_fuel : nextTime n t (state n t a (fuel n)) = none := by
  -- while events remain, each step lowers the potential
  have key : ∀ m, (∀ k < m, nextTime n t (state n t a k) ≠ none) →
      potential n (state n t a m) + m ≤ 3 * n + 1 := by
    intro m
    induction m with
    | zero => intro _; rw [state_zero, potential_init]
    | succ m ih =>
      intro h
      have hm := ih fun k hk => h k (by omega)
      obtain ⟨τ', hτ⟩ := Option.ne_none_iff_exists'.1 (h m (by omega))
      have := potential_step_lt (a := a) hτ
      rw [state_succ, advance_of_some hτ]
      omega
  by_contra hne
  -- some earlier state has no event, and every later state equals it
  have : ∃ k < fuel n, nextTime n t (state n t a k) = none := by
    by_contra hall
    push Not at hall
    have := key (fuel n) hall
    unfold fuel at this; omega
  obtain ⟨k, hk, hkn⟩ := this
  have hstay : ∀ m, k ≤ m → state n t a m = state n t a k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih => rw [state_succ, ih, advance_eq_self hkn]
  exact hne (by rw [hstay _ hk.le]; exact hkn)

-- The heights of the event-driven system are the continued-lines heights.
theorem height_eq_clHeight (ht : IsOrderedInput n t a) {i : ℕ} (hi : i ≤ n) {s : ℝ}
    (hs : 0 ≤ s) : height n t a i s = clHeight t a n i s := by
  set k := stateIndex n t a s with hkdef
  have hP0 : (state n t a 0).time ≤ s := by rw [state_zero]; exact hs
  have hk : (state n t a k).time ≤ s :=
    Nat.findGreatest_spec (P := fun m => (state n t a m).time ≤ s) (n := fuel n) (Nat.zero_le _) hP0
  have hkF : k ≤ fuel n := Nat.findGreatest_le _
  have hI := inv_state ht k
  have hcand : ∀ c ∈ candidates n t (state n t a k), s ≤ c := by
    intro c hc
    have hne : (candidates n t (state n t a k)).Nonempty := ⟨c, hc⟩
    have hτ : nextTime n t (state n t a k) = some ((candidates n t _).min' hne) := by
      rw [nextTime, dite_eq_left_of_eq_true (eq_true hne)]
    refine le_trans ?_ (min'_le _ _ hc)
    by_cases hkF' : k < fuel n
    · have hnot := Nat.findGreatest_is_greatest (P := fun m => (state n t a m).time ≤ s)
        (Nat.lt_succ_self k) (Nat.succ_le_of_lt hkF')
      have e : state n t a (k + 1) = step n t a (state n t a k) ((candidates n t _).min' hne) := by
        rw [state_succ, advance_of_some hτ]
      rw [e] at hnot
      push Not at hnot
      exact hnot.le
    · have : k = fuel n := le_antisymm hkF (not_lt.1 hkF')
      have h2 := nextTime_state_fuel (t := t) (a := a) (n := n)
      rw [← this, hτ] at h2
      exact absurd h2 (by simp)
  have hmov := hI.clHeight_eq_moved ht hk
    (fun hb => by
      have := hcand _ (mem_candidates.2 (Or.inl ⟨hb, rfl⟩))
      exact this.trans (max_le (hI.next_birth hb) le_rfl))
    (fun j hj hp => hcand _ (mem_candidates.2 (Or.inr (Or.inl ⟨j, hj, hp, rfl⟩))))
    (fun j hj hp => hcand _ (mem_candidates.2 (Or.inr (Or.inr ⟨j, hj, hp, rfl⟩)))) hi
  rw [hmov, movedHeight, height]
  split_ifs with hal
  · rfl
  · rw [(hI.other i hal).2]; ring

end Heights

end Domains.Biology.PopulationGenetics.InteractingTrajectories
