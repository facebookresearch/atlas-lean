/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # The fewest unequal ballot grades behind a bloc at equal marginal grades -/

@[expose] public section
namespace MathlibExt.GameTheory.GradePairingMajority

/-- **Numbers of ballots favoring each of two candidates.** A ballot is a pair
of whole grades, first candidate then second. Count strict personal comparisons
each way; an equal-grade ballot counts in neither column. Unequal-score voters
are precisely the sum of these two counts. Restricting grade ranges and matching
the complete anonymous grade registers is done separately below.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns choice
on voter profiles. The paired grades and the count of disagreements are specified here. -/
def counts (L : List (ℕ × ℕ)) : ℕ × ℕ :=
  ((L.map fun z => if z.2<z.1 then 1 else 0).sum, (L.map fun z => if z.1<z.2 then 1 else 0).sum)

/-- **A bloc of upward grade changes needs a sharp number of offsetting voters.**
Both published grade histograms must be identical, with whole grades from zero
through $H>0$. Fix any positive number of voters giving the first candidate a higher
grade; write it $Hk+r$ with $k≥0$ and $1≤r≤H$. Across all electorates with these
properties, the least number giving different grades is $Hk+r+k+1$. It is attained
with no ties. No particular common histogram or total population is prescribed.
If $r=H$, in every minimizing electorate every nontied ballot either favors the first
candidate by exactly one grade or gives it zero against the second candidate's $H$.
Equal-grade voters may be added without changing the minimum. The number of upward
comparisons is fixed; the question is how many other voters must offset them.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, refers to voter
preferences. The minimum supporting and offsetting ballot count is derived here. -/
theorem disagreement (H k r : ℕ) (rem : 0 < r ∧ r ≤ H) :
    let t := H * k + r
    let ok := fun L : List (ℕ × ℕ) => (∀ z ∈ L, z.1≤H ∧ z.2≤H) ∧
      (L.map Prod.fst).Perm (L.map Prod.snd) ∧ (counts L).1=t
    let moved := fun L => (counts L).1 + (counts L).2
    IsLeast {n : ℕ | ∃ L, ok L ∧ moved L=n} (t + k + 1) ∧
      (∃ L, ok L ∧ L.length=t + k + 1 ∧ moved L=L.length) ∧
      ∀ L, ok L → moved L=t + k + 1 → r=H → ∀ z ∈ L,
        z.1=z.2 ∨ z.1=z.2 + 1 ∨ (z.1=0 ∧ z.2=H) := by
  intro t ok moved
  let top := fun z : ℕ × ℕ => if z.2<z.1 then 1 else 0
  let bot := fun z : ℕ × ℕ => if z.1<z.2 then 1 else 0
  let slack := fun z : ℕ × ℕ => (z.1 + H * bot z) - (z.2 + top z)
  have budget (z : ℕ × ℕ) (cap : z.1≤H ∧ z.2≤H) : slack z + z.2 + top z=z.1 + H * bot z := by
    dsimp [slack, top, bot]; split_ifs <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega
  have acct (L : List (ℕ × ℕ)) (cap : ∀ z ∈ L, z.1≤H ∧ z.2≤H) :
      (L.map slack).sum + (L.map Prod.snd).sum + (counts L).1=
        (L.map Prod.fst).sum + H * (counts L).2 := by
    change (L.map slack).sum + (L.map Prod.snd).sum + (L.map top).sum=
      (L.map Prod.fst).sum + H * (L.map bot).sum
    induction L with
    | nil => simp
    | cons z L ih =>
      have a := budget z (cap z (List.mem_cons_self ..))
      have b := ih (fun w hw => cap w (List.mem_cons_of_mem _ hw))
      simp only [List.map_cons, List.sum_cons]; nlinarith only [a, b]
  have tally L (valid : ok L) : (L.map slack).sum + t=H * (counts L).2 := by
    have b := acct L valid.1; rw [valid.2.1.sum_eq, valid.2.2] at b; omega
  have lower L (valid : ok L) : t + k + 1≤moved L := by
    have a := tally L valid; have b := valid.2.2; dsimp [moved]; by_contra no
    have small : (counts L).2≤k := by omega
    have z := Nat.mul_le_mul_left H small; dsimp [t] at a; omega
  let cycle := fun j : ℕ => ((List.range j).map fun i => (i + 1, i))++[(0, j)]
  have block j (pos : 0<j) (bound : j≤H) :
      (∀ z ∈ cycle j, z.1≤H ∧ z.2≤H) ∧ ((cycle j).map Prod.fst).Perm ((cycle j).map Prod.snd) ∧
        counts (cycle j)=(j, 1) ∧ (cycle j).length=j + 1 := by
    refine ⟨?_, ?_, ?_, by simp [cycle]⟩
    · intro z hz; dsimp [cycle] at hz; rcases List.mem_append.mp hz with l|s
      · obtain ⟨i, mem, rfl⟩ := List.mem_map.mp l; have e := List.mem_range.mp mem
        exact ⟨by omega, by omega⟩
      · have eq : z=(0, j) := by simpa using s
        subst z; exact ⟨Nat.zero_le _, bound⟩
    · dsimp [cycle]
      simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]
      change (((List.range j).map Nat.succ)++[0]).Perm (((List.range j).map id)++[j])
      rw [List.map_id]
      rw [← List.range_succ]; rw [List.range_succ_eq_map]; exact List.perm_append_singleton 0 _
    · simp [cycle, counts, List.map_map, Function.comp_def, pos]
  have join (A B : List (ℕ × ℕ)) : counts (A++B)=
      ((counts A).1 + (counts B).1, (counts A).2 + (counts B).2) := by
    simp [counts, List.sum_append]
  have make (j : ℕ) : ∃ L : List (ℕ × ℕ), (∀ z ∈ L, z.1≤H ∧ z.2≤H) ∧
      (L.map Prod.fst).Perm (L.map Prod.snd) ∧ counts L=(H * j + r, j + 1) ∧
        L.length=H * j + r + j + 1 := by
    induction j with
    | zero =>
      have b := block r rem.1 rem.2
      exact ⟨cycle r, b.1, b.2.1, by simpa using b.2.2.1, by simpa using b.2.2.2⟩
    | succ j ih =>
      obtain ⟨L, cap, perm, num, len⟩ := ih; have b := block H (rem.1.trans_le rem.2) le_rfl
      refine ⟨L++cycle H, ?_, ?_, ?_, ?_⟩
      · intro z mem; rcases List.mem_append.mp mem with h | h; exacts [cap z h, b.1 z h]
      · simpa only [List.map_append] using perm.append b.2.1
      · rw [join, num, b.2.2.1]; simp only [Nat.mul_succ]; congr 1; omega
      · rw [List.length_append, len, b.2.2.2, Nat.mul_succ]; omega
  obtain ⟨L, cap, perm, num, len⟩ := make k
  have yes : ok L := ⟨cap, perm, congrArg Prod.fst num⟩
  have size : moved L=t + k + 1 := by dsimp [moved, t]; rw [num]; simp only; omega
  refine ⟨⟨⟨L, yes, size⟩, fun n ⟨M, v, h⟩ => h ▸ lower M v⟩,⟨L, yes, len, size.trans len.symm⟩, ?_⟩
  intro M v equal full z mem; have ac := tally M v; have up := v.2.2; dsimp [moved] at equal
  have down : (counts M).2=k + 1 := by omega
  rw [down] at ac; dsimp [t] at ac; rw [full, Nat.mul_succ] at ac
  have zero : (M.map slack).sum=0 := by omega
  have s : slack z=0 := (List.sum_eq_zero_iff.mp zero) _ (List.mem_map.mpr ⟨z, mem, rfl⟩)
  have eq := budget z (v.1 z mem); rw [s, zero_add] at eq; have b := v.1 z mem
  dsimp [top, bot] at eq
  split_ifs at eq <;> simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at eq <;> omega

end MathlibExt.GameTheory.GradePairingMajority
