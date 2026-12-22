/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A single endpoint bid can displace every winning job -/

@[expose] public section
namespace MathlibExt.GameTheory.AdjacentJobPivotCascade
open Finset

/-- **Total reported value from a feasible job schedule on a path.** Jobs occupy
positions zero through $N$. Each uses its incident links and values their total at
those links' given integer weights. Thus on a schedule with no adjacent jobs each
covered link contributes once. Job zero adds a signed adjustment $d$ to its own bid.
Only schedule bits on the path matter; there is no wraparound link.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.3, p. 285, concerns jobs requiring
neighboring links. The edge-based values and variable endpoint bid are defined here. -/
def welfare (N : ℕ) (w : ℕ → ℤ) (d : ℝ) (x : ℕ → Bool) : ℝ :=
  (∑ i ∈ range N, if x i || x (i + 1) then (w i : ℝ) else 0) + (if x 0 then d else 0)

/-- **One marginal bid can switch the entire optimal allocation with distinct baseline bids.**
For every even number $2n$ of jobs with $n≥2$, there are positive integer link values
for which the original job values are all positive and pairwise different. At zero
adjustment exactly the two alternating schedules maximize welfare. For *every* strictly
positive endpoint adjustment the unique optimum starts at the endpoint; for every
negative adjustment it starts at the next job. Uniqueness is of the in-path decisions.
Hence crossing the threshold displaces all incumbent winners, rather than only the job
whose bid changes. Maximization tests every schedule respecting the neighboring links.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.3, p. 285, gives a path allocation
setting. The distinct bids and the simultaneous displacement are constructed here. -/
theorem cascade (n : ℕ) (several : 2 ≤ n) : ∃ w : ℕ → ℤ, (∀ i, 0<w i) ∧
    let N := 2 * n - 1
    let bid := fun i : ℕ => (if i=0 then 0 else w (i - 1)) + (if i=N then 0 else w i)
    (∀ i ≤ N, 0<bid i) ∧ (∀ i ≤ N,∀ j ≤ N, bid i=bid j → i=j) ∧
      ∀ d : ℝ, let legal := fun x : ℕ → Bool => ∀ i<N, x i=true → x (i + 1)=false
        let best := fun x => legal x ∧ ∀ y, legal y → welfare N w d y≤welfare N w d x
        ∀ x, best x ↔ (∀ i<N, x (i + 1)= !x i) ∧ (0<d → x 0=true) ∧ (d<0 → x 0=false) := by
  let w := fun i : ℕ => 4 * (i:ℤ) + 1
  refine ⟨w, fun i => by dsimp [w]; omega, ?_⟩; intro N bid
  have len : N=2 * n - 1 := rfl
  have b0 : bid 0=1 := by simp [bid, w, show 0≠N by omega]
  have bN : bid N=4 * (N:ℤ) - 3 := by dsimp [bid, w]; split_ifs <;> omega
  have bm i (a : 0 < i) (b : i<N) : bid i=8 * (i:ℤ) - 2 := by dsimp [bid, w]; split_ifs <;> omega
  have form i (lim : i≤N) : bid i=
        if i=0 then 1 else if i=N then 4 * (N:ℤ) - 3 else 8 * (i:ℤ) - 2 := by
    split_ifs with a b
    · simpa only [a] using b0
    · simpa only [b] using bN
    · exact bm _ (by omega) (by omega)
  refine ⟨fun i hi => ?_, fun i hi j hj eq => ?_, ?_⟩
  · rw [form i hi]; split_ifs <;> omega
  · rw [form i hi, form j hj] at eq; split_ifs at eq <;> omega
  · intro d legal best x
    let T : ℝ := ∑ i ∈ range N, (w i : ℝ)
    let hit := fun (z : ℕ → Bool) i => z i || z (i + 1)
    let value := fun (z : ℕ → Bool) i => if hit z i then (w i : ℝ) else 0
    let premium := fun z : ℕ → Bool => if z 0 then d else 0
    have wp i : (0 : ℝ)<w i := by dsimp [w]; push_cast; positivity
    have bound z : (∑ i ∈ range N, value z i)≤T := by
      apply sum_le_sum; intro i _; dsimp [value]
      split_ifs <;> first | exact le_rfl | exact (wp i).le
    have full z : (∑ i ∈ range N, value z i)=T ↔ ∀ i<N, hit z i=true := by
      constructor
      · intro eq i hi; by_contra no
        have p := single_le_sum (s := range N) (f := fun i => (w i : ℝ) - value z i)
            (fun j _ => by dsimp [value]; split_ifs <;> linarith only [wp j]) (mem_range.mpr hi)
        rw [sum_sub_distrib, eq] at p; change (w i : ℝ) - value z i≤T - T at p
        simp only [value, ite_eq_right no, sub_zero, sub_self] at p; exact (wp i).not_ge p
      · intro h; apply sum_congr rfl; intro i hi; simp [value, h i (mem_range.mp hi)]
    let ref := fun i : ℕ => if 0 ≤ d then decide (i % 2=0) else decide (i % 2=1)
    have flip i : ref (i + 1)= !ref i := by
      apply Bool.eq_iff_iff.mpr; dsimp [ref]; split_ifs <;> simp <;> omega
    have valid : legal ref := by intro i _ h; simp [flip, h]
    have hits : ∀ i<N, hit ref i=true := by intro i _; dsimp [hit]; rw [flip]; cases ref i <;> rfl
    have earn : premium ref=max d 0 := by
      dsimp [premium, ref]; by_cases v : 0≤d
      · simp [v]
      · simp [v, max_eq_right (le_of_not_ge v)]
    have refval : welfare N w d ref=T + max d 0 := by
      change (∑ i ∈ range N, value ref i) + premium ref=_
      rw [(full ref).2 hits, earn]
    have pb z : premium z≤max d 0 := by
      dsimp [premium]; split_ifs <;> first | exact le_max_left .. | exact le_max_right ..
    constructor
    · rintro ⟨ok, win⟩; have test := win ref valid; rw [refval] at test
      change T + max d 0≤(∑ i ∈ range N, value x i) + premium x at test
      have all := (full x).1 (le_antisymm (bound x) (by linarith only [test, pb x]))
      have eq : premium x=max d 0 := le_antisymm (pb x) (by linarith only [test, bound x])
      refine ⟨?_, ?_, ?_⟩
      · intro i hi; have h := all i hi; dsimp [hit] at h; have z := ok i hi
        cases u : x i <;> cases v : x (i + 1) <;> simp [u, v] at h z ⊢
      · intro pos; dsimp [premium] at eq; rw [max_eq_left pos.le] at eq; split_ifs at eq with hv
        · exact hv
        · linarith only [eq, pos]
      · intro neg; dsimp [premium] at eq; rw [max_eq_right neg.le] at eq
        cases v : x 0 <;> simp_all
    · rintro ⟨alt, p, m⟩
      have ok : legal x := by intro i hi a; rw [alt i hi, a]; rfl
      have all : ∀ i<N, hit x i=true := by intro i hi; dsimp [hit]; rw [alt i hi]; cases x i <;> rfl
      have eq : premium x=max d 0 := by
        dsimp [premium]; rcases lt_trichotomy d 0 with l|e|g
        · simp [m l, max_eq_right l.le]
        · simp [e]
        · simp [p g, max_eq_left g.le]
      refine ⟨ok, ?_⟩; intro y _; change _ + premium y≤(∑ i ∈ range N, value x i) + premium x
      rw [(full x).2 all, eq]; exact add_le_add (bound y) (pb y)

end MathlibExt.GameTheory.AdjacentJobPivotCascade
