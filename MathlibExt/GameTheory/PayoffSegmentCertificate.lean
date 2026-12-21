/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Equilibrium tests on a segment of payoff tables -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PayoffSegmentCertificate

open Finset

/-- **Deviation gain on a payoff segment.** Fix a proposed strategy profile. For a given
unilateral deviation, $a,b$ are its gains relative to that profile at the two endpoint
games; the profile and deviating strategy do not change with the parameter. At mixture
weight $t$ on the second payoff table its gain is $(1-t)a+tb$. Equilibrium requires
nonpositive unilateral gains, or gains at most $e$ for tolerance $e$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.2.1, p. 77, compares unilateral
mixed payoffs. The interpolated deviation gain is defined here. -/
def gain (a b t : ℝ) := (1 - t) * a + t * b

/-- **Interval allowed by one deviation.** The allowable parameter lies in $[0,1]$ and
keeps its affine gain at most $e$. A falling gain gives lower endpoint
$\max(0,(a-e)/(a-b))$ and upper endpoint one. A rising gain gives lower endpoint zero and
upper endpoint $\min(1,(e-a)/(b-a))$. A constant gain is allowed everywhere or nowhere;
the impossible interval is encoded by lower endpoint two and upper endpoint one. No division
by zero is used in a constant-gain test.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.2.1, p. 77, uses weak best-response
comparisons. The endpoint criterion is proved here. -/
theorem interval (a b e t : ℝ) : let lo := if b<a then max 0 ((a - e) / (a - b)) else
      if a=b ∧ e<a then 2 else 0
    let hi := if a<b then min 1 ((e - a) / (b - a)) else 1
    (t ∈ Set.Icc (0 : ℝ) 1 ∧ gain a b t ≤ e) ↔ t ∈ Set.Icc lo hi := by
  intro lo hi; dsimp only [lo, hi, gain]; simp only [Set.mem_Icc]
  rcases lt_trichotomy a b with lt|rfl|gt
  · simp only [lt.not_gt, ite_false, lt.ne, false_and, ite_true, lt, le_min_iff]
    rw [le_div_iff₀ (sub_pos.mpr lt)]; constructor <;> grind
  · simp only [lt_irrefl, ite_false, true_and]; split_ifs <;> constructor <;> grind
  · simp only [gt, ite_true, gt.not_gt, ite_false, max_le_iff]; rw [div_le_iff₀ (sub_pos.mpr gt)]
    constructor <;> grind

/-- **Two-deviation certificate for a whole segment.** For any nonempty finite family of
endpoint gain pairs, one mixture keeps all gains at most $e$ if and only if every pair of
deviations admits a common mixture (the mixture may depend on the pair). In fact two specific
deviations suffice for the full set of feasible parameters. If their intervals are disjoint
there is no feasible profile parameter.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.2.1, p. 77, defines mixed equilibrium
through unilateral comparisons. The pairwise criterion in the second conjunct is the
one-dimensional case of Helly's theorem (in Mathlib, `Convex.helly_theorem'`), since each
deviation allows an interval of parameters. The first conjunct, two fixed deviations cutting
out the whole feasible set, is proved here. -/
theorem certificate {I : Type*} [Finite I] [Nonempty I] (a b : I → ℝ) (e : ℝ) :
    let ok := fun i t => t ∈ Set.Icc (0 : ℝ) 1 ∧ gain (a i) (b i) t ≤ e
    (∃ i j : I, ∀ t, (∀ k, ok k t) ↔ ok i t ∧ ok j t) ∧
      ((∃ t, ∀ k, ok k t) ↔ ∀ i j, ∃ t, ok i t ∧ ok j t) := by
  classical
  let _ := Fintype.ofFinite I
  intro ok
  let L := fun i => if b i<a i then max 0 ((a i - e) / (a i - b i)) else
    if a i=b i ∧ e<a i then (2 : ℝ) else 0
  let H := fun i => if a i<b i then min 1 ((e - a i) / (b i - a i)) else (1 : ℝ)
  have row (i t) : ok i t ↔ L i ≤ t ∧ t ≤ H i := interval ..
  obtain ⟨i, _, imax⟩ := exists_max_image univ L univ_nonempty
  obtain ⟨j, _, jmin⟩ := exists_min_image univ H univ_nonempty
  have eq (t) : (∀ k, ok k t) ↔ ok i t ∧ ok j t := by
    refine ⟨fun all => ⟨all i, all j⟩, ?_⟩; rintro ⟨hi, hj⟩ k; apply (row k t).2
    exact ⟨(imax k (mem_univ _)).trans ((row i t).1 hi).1,
      ((row j t).1 hj).2.trans (jmin k (mem_univ _))⟩
  refine ⟨⟨i, j, eq⟩,⟨?_, ?_⟩⟩
  · rintro ⟨t, all⟩ k l; exact ⟨t, all k, all l⟩
  · intro pairs; obtain ⟨t, h⟩ := pairs i j; exact ⟨t, (eq t).2 h⟩

/-- **Mixed deviations give the same parameter test.** At a fixed interpolation weight,
all lotteries over a finite set of pure deviations have expected gain at most $e$ exactly
when every pure deviation has gain at most $e$. There is no sign assumption on the endpoint
gains.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.2.1, p. 77, tests mixed strategies.
The parameterwise finite-lottery version is proved here. -/
theorem mixed {I : Type*} [Fintype I] (a b : I → ℝ) (t e : ℝ) :
    (∀ i, gain (a i) (b i) t ≤ e) ↔ ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ i, p i * gain (a i) (b i) t) ≤ e := by
  classical
  constructor
  · intro h p nn mass; calc
      _ ≤ ∑ i, p i * e := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (nn i)
      _ = e := by rw [← sum_mul, mass, one_mul]
  · intro all i; let p := fun j => if j=i then (1 : ℝ) else 0
    have z := all p (fun j => by dsimp [p]; split_ifs <;> norm_num) (by simp [p])
    simpa [p, ite_mul] using z

end MathlibExt.GameTheory.PayoffSegmentCertificate
