/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Loss scales identified by a normalized exponential-weights trace -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.InverseExpertTrace

open Finset

/-- **Loss log explaining a published weight trajectory.** Over $n$ rounds on finitely
many actions, all observed normalized probabilities $p_{ti}$ are strictly positive. A
loss log has entries in $[0,1]$. At rate $e≥0$ it explains the trace if the next observed
weights are proportional to $p_{ti}\exp(-e\ell_{ti})$, with one positive normalizer in
each round. No observation after the final weights is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.3, equation (18.8), p. 318, updates weights
by exponential loss factors. The inverse explanation test is defined here. -/
def Explains {I : Type*} (n : ℕ) (e : ℝ) (p loss : ℕ → I → ℝ) := ∀ t<n,
  (∀ i, loss t i ∈ Set.Icc 0 1) ∧ ∃ Z > 0, ∀ i, p (t + 1) i * Z=p t i * Real.exp (-e * loss t i)

private theorem logs {I : Type*} (n : ℕ) (e : ℝ) (p loss : ℕ → I → ℝ)
    (pos : ∀ t i, 0 < p t i) : Explains n e p loss ↔ ∀ t<n,
      (∀ i, loss t i ∈ Set.Icc 0 1) ∧ ∃ z : ℝ, ∀ i,
        e * loss t i=Real.log (p t i) - Real.log (p (t + 1) i) + z := by
  constructor
  · intro h t ht; obtain ⟨b, Z, zp, eq⟩ := h t ht; refine ⟨b,-Real.log Z, ?_⟩
    intro i; have w := congrArg Real.log (eq i)
    rw [Real.log_mul (pos ..).ne' zp.ne',
      Real.log_mul (pos ..).ne' (Real.exp_pos _).ne', Real.log_exp] at w
    linarith
  · intro h t ht; obtain ⟨b, z, eq⟩ := h t ht; refine ⟨b, Real.exp (-z), Real.exp_pos _, ?_⟩
    intro i
    rw [← Real.exp_log (pos (t + 1) i),← Real.exp_log (pos t i),← Real.exp_add,← Real.exp_add]
    congr 1; linarith [eq i]

/-- **Rate identification from log-odds motion.** Let $g_{ti}=\log p_{ti}-\log p_{t+1,i}$.
A nonnegative learning rate admits some explaining bounded loss log if and only if each
round's largest $g_{ti}$ minus its smallest is at most the rate. Thus the least rate is the
largest of the observed spreads (zero for an empty trace). For a positive rate every
possible scaled loss row is $g_t$ plus a common scalar, bounded below by $-\min_i g_{ti}$
and above by $e-\max_i g_{ti}$. At zero rate a constant normalized trace is required; its
losses are then unrestricted within their ranges.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.3, equation (18.8), p. 318, gives the
forward update. The inverse feasibility and loss offsets are proved here. -/
theorem identify {I : Type*} [Fintype I] [Nonempty I] (n : ℕ) (e : ℝ) (ne : 0 ≤ e)
    (p : ℕ → I → ℝ) (pos : ∀ t i, 0 < p t i) :
    let g := fun t i => Real.log (p t i) - Real.log (p (t + 1) i)
    let l := fun t => univ.inf' univ_nonempty (g t); let u := fun t => univ.sup' univ_nonempty (g t)
    ((∃ loss, Explains n e p loss) ↔ ∀ t<n, u t - l t ≤ e) ∧
      (∀ loss, Explains n e p loss ↔ ∀ t<n, (∀ i, loss t i ∈ Set.Icc 0 1) ∧
        ∃ z ∈ Set.Icc (-(l t)) (e - u t), ∀ i, e * loss t i=g t i + z) := by
  classical
  intro g l u
  have low t i : l t ≤ g t i := inf'_le (g t) (mem_univ i)
  have high t i : g t i ≤ u t := le_sup' (g t) (mem_univ i)
  have classify loss : Explains n e p loss ↔ ∀ t<n, (∀ i, loss t i ∈ Set.Icc 0 1) ∧
      ∃ z ∈ Set.Icc (-(l t)) (e - u t), ∀ i, e * loss t i=g t i + z := by
    rw [logs n e p loss pos]; constructor
    · intro h t ht; obtain ⟨b, z, eq⟩ := h t ht
      obtain ⟨i, _, il⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty (g t)
      obtain ⟨j, _, ju⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty (g t)
      change l t=g t i at il; change u t=g t j at ju
      change ∀ i, e * loss t i=g t i + z at eq; refine ⟨b, z,⟨?_, ?_⟩, eq⟩
      · linarith [eq i, mul_nonneg ne (b i).1]
      · linarith [eq j, mul_le_mul_of_nonneg_left (b j).2 ne]
    · intro h t ht; obtain ⟨b, z, _, eq⟩ := h t ht; exact ⟨b, z, eq⟩
  refine ⟨⟨?_, ?_⟩, classify⟩
  · rintro ⟨loss, h⟩ t ht; obtain ⟨_, _,⟨lo, hi⟩, _⟩ := (classify loss).1 h t ht; linarith
  · intro spread; rcases ne.eq_or_lt with eq|ep
    · refine ⟨fun _ _ => 0, (classify _).2 ?_⟩; intro t ht
      refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩,-l t,⟨le_rfl, by linarith [spread t ht]⟩, ?_⟩
      intro i; linarith [low t i, high t i, spread t ht]
    · let loss := fun t i => (g t i - l t) / e
      refine ⟨loss, (classify _).2 ?_⟩; intro t ht
      refine ⟨fun i => ⟨div_nonneg (sub_nonneg.mpr (low t i)) ep.le,
        (div_le_one ep).2 (by linarith [spread t ht, high t i])⟩,
        -l t,⟨le_rfl, by linarith [spread t ht]⟩, ?_⟩
      intro i; dsimp [loss]; field_simp; ring

/-- **Regret identifiable without the loss levels.** For any explaining loss log and any
fixed expert $j$, the learner’s cumulative loss minus that expert’s cumulative loss is identified
after multiplying by the rate. Sum the weighted
log-ratios over all rounds and subtract $\log p_{0j}-\log p_{nj}$. No unknown per-round
loss offset appears, including for a nonuniform starting distribution.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, uses cumulative loss
against a fixed action. The exact trace reconstruction is proved here. -/
theorem regret {I : Type*} [Fintype I] (p loss : ℕ → I → ℝ) (n : ℕ) (e : ℝ) (j : I)
    (pos : ∀ t i, 0 < p t i) (unit : ∀ t, (∑ i, p t i) = 1) (h : Explains n e p loss) :
    e * (∑ t ∈ range n, ((∑ i, p t i * loss t i) - loss t j)) =
      (∑ t ∈ range n,∑ i, p t i * (Real.log (p t i) - Real.log (p (t + 1) i)))+
        Real.log (p n j) - Real.log (p 0 j) := by
  have row t (ht : t<n) : e * ((∑ i, p t i * loss t i) - loss t j) =
      (∑ i, p t i * (Real.log (p t i) - Real.log (p (t + 1) i)))+
        (Real.log (p (t + 1) j) - Real.log (p t j)) := by
    obtain ⟨_, z, eq⟩ := (logs n e p loss pos).1 h t ht
    have one i : e * (p t i * loss t i)=
        p t i * (Real.log (p t i) - Real.log (p (t + 1) i)) + p t i * z := by
      rw [mul_left_comm, eq]; ring
    rw [mul_sub, mul_sum]; simp_rw [one, sum_add_distrib,← sum_mul, unit, one_mul]; rw [eq]; ring
  rw [mul_sum]
  calc _ = _ := sum_congr rfl fun t ht => row t (mem_range.mp ht)
       _ = _ := by rw [sum_add_distrib, sum_range_sub (fun t => Real.log (p t j))]; ring

end MathlibExt.GameTheory.InverseExpertTrace
