/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

private def leap (r i : ℕ) := if i<r then i else i+1

private theorem leapMono (r : ℕ) : StrictMono (leap r) := by
  intro i j lt; dsimp [leap]; split <;> split <;> omega

private theorem skipMin (p : ℕ → ℝ) (r t : ℕ) (mono : StrictMono p) :
    p r*(∏ i∈range t,p (leap r i))=(∏ i∈range t,p i)*max (p r) (p t) := by
  induction t with
  | zero => simp [max_eq_left (mono.monotone (Nat.zero_le _))]
  | succ t ih =>
    rw [prod_range_succ,prod_range_succ,←mul_assoc,ih]; dsimp only [leap]
    by_cases h : t<r
    · simp only [h,ite_true,max_eq_left (mono.monotone h.le),max_eq_left (mono.monotone h)]; ring
    · simp only [h,ite_false,max_eq_right (mono.monotone (show r≤t by omega)),
        max_eq_right (mono.monotone (show r≤t+1 by omega))]

private theorem leastLeap (r t : ℕ) (f : ℕ → ℕ) (inc : StrictMono f)
    (avoid : ∀ i < t, f i ≠ r) : ∀ i<t,leap r i≤f i := by
  intro i hi; have base := inc.id_le i
  by_cases small : i<r
  · simpa [leap,small] using base
  · have rr : r<f r := lt_of_le_of_ne (inc.id_le r) (avoid r (by omega)).symm
    have jump (j : ℕ) (hj : r≤j) : j<f j := by
      induction j,hj using Nat.le_induction with
      | base => exact rr
      | succ j _ ih => exact lt_of_le_of_lt ih (inc (Nat.lt_succ_self j))
    simpa [leap,small] using jump i (by omega)

/-- **Only the two central sensors start a fastest search for disagreement at every deadline.**
Use each binary sensor at most once, stopping when both signs have appeared. The sorted
success probabilities are distinct and complementary in pairs, on ranks $0$ to $N=2m+1$.
After the first sign is seen the remaining choices may depend on it. If the first rank
is $r$ and at most $t$ further sensors may be used, minimize the probability of still
having just one sign. It is $A_t[\max(p_r,p_t)+\max(1-p_r,p_t)]$, where $A_t$ is the
product of the first $t$ probabilities. On the positive branch try the lowest unused
ranks; on the negative branch try the highest. The displayed schedules use increasing
indices from the low and high ends respectively. Their order within either branch does
not affect survival at a fixed deadline. The optimal starting ranks at that deadline are
exactly those between $p_t$ and its complement (in either order). In particular just the
two central starting ranks attain the optimum simultaneously at *every* deadline.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent sensor draws. The
deadline-dependent starting band and its common optimal pair are proved here. -/
theorem fastest_disagreement_first_sensor (m : ℕ) (p : ℕ → ℝ) (inc : StrictMono p)
    (pos : ∀ i, 0 < p i) (symm : ∀ i ≤ 2 * m + 1, p (2 * m + 1 - i) = 1 - p i) :
    let N := 2*m+1; let A := fun t => ∏ i∈range t,p i
    let W := fun r t => A t*(max (p r) (p t)+max (1-p r) (p t))
    let ok := fun r t (f : ℕ → ℕ) => StrictMono f ∧ ∀ i<t,f i≤N ∧ f i≠r
    let S := fun r t (f g : ℕ → ℕ) => p r*(∏ i∈range t,p (f i))+(1-p r)*(∏ i∈range t,p (g i))
    (∀ r≤N,∀ t≤N,IsLeast {w | ∃ f g,ok r t f ∧ ok (N-r) t g ∧ S r t f g=w} (W r t)) ∧
      (∀ r≤N,∀ t≤N,(W r t=A t*max 1 (2*p t) ↔ p r∈Set.Icc (min (p t) (1-p t))
        (max (p t) (1-p t)))) ∧
      ∀ r≤N,(∀ t≤N,W r t=A t*max 1 (2*p t)) ↔ r=m ∨ r=m+1 := by
  intro N A W ok S
  have pp t : 0<A t := prod_pos fun i _ => pos i
  have flank r t (ht : t≤N) : ok r t (leap r) := by
    refine ⟨leapMono r,?_⟩; intro i hi; dsimp only [leap]; split <;> omega
  have cmp r t f (hf : ok r t f) : (∏ i∈range t,p (leap r i))≤∏ i∈range t,p (f i) := by
    have point i (h : i<t) := inc.monotone (leastLeap r t f hf.1 (fun j hj => (hf.2 j hj).2) i h)
    have sub n (hn : n≤t) : (∏ i∈range n,p (leap r i))≤∏ i∈range n,p (f i) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [prod_range_succ,prod_range_succ]
        exact mul_le_mul (ih (by omega)) (point n (by omega)) (pos _).le
          (prod_nonneg fun i _ => (pos _).le)
    exact sub t le_rfl
  have box r t : W r t=A t*max 1 (2*p t) ↔ p r∈Set.Icc (min (p t) (1-p t)) (max (p t) (1-p t)) := by
    dsimp only [W]; rw [mul_right_inj' (pp t).ne']; simp only [Set.mem_Icc]; constructor <;>
      intro h <;> first | (constructor <;> grind) | grind
  have mirror i (hi : i≤N) : p (N-i)=1-p i := symm i hi
  have middle : p (m+1)=1-p m := by
    simpa [N,show 2*m+1-m=m+1 by omega] using mirror m (by dsimp [N]; omega)
  refine ⟨?_,fun r _ t _ => box r t,?_⟩
  · intro r hr t ht; have h := mirror r hr
    have H : S r t (leap r) (leap (N-r))=W r t := by
      dsimp only [S,W,A]; rw [←h,skipMin p r t inc,skipMin p (N-r) t inc]; ring
    refine ⟨⟨_,_,flank r t ht,flank _ t ht,H⟩,?_⟩
    rintro w ⟨f,g,hf,hg,rfl⟩; rw [←H]; dsimp only [S]
    exact add_le_add (mul_le_mul_of_nonneg_left (cmp r t f hf) (pos r).le)
      (mul_le_mul_of_nonneg_left (cmp (N-r) t g hg) (h ▸ (pos (N-r)).le))
  · intro r hr; constructor
    · intro all; have b := (box r m).mp (all m (by dsimp [N]; omega))
      rw [←middle,min_eq_left (inc.monotone (Nat.le_succ _)),
        max_eq_right (inc.monotone (Nat.le_succ _))] at b
      have l := inc.le_iff_le.mp b.1; have u := inc.le_iff_le.mp b.2; omega
    · intro which t ht; apply (box r t).mpr; rw [←mirror t ht]; have order : m≤r ∧ r≤m+1 := by omega
      by_cases first : t≤m
      · have i : t≤r := by omega
        have j : r≤N-t := by dsimp [N]; omega
        exact ⟨(min_le_left ..).trans (inc.monotone i),(inc.monotone j).trans (le_max_right ..)⟩
      · have i : N-t≤r := by dsimp [N]; omega
        have j : r≤t := by omega
        exact ⟨(min_le_right ..).trans (inc.monotone i),(inc.monotone j).trans (le_max_left ..)⟩

end MathlibExt.Probability
