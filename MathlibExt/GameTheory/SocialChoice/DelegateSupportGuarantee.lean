/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Choosing a central decision from district verdicts alone -/

@[expose] public section
namespace MathlibExt.GameTheory.DelegateSupportGuarantee
open Finset

/-- **Popular support for the side chosen from district verdicts.** District $i$ has
$n_i$ participants and votes yes when its yes count reaches $k_i$. The central rule sees
only the set of yes districts and chooses a binary outcome. Its support is the number
of individuals voting for the chosen side. Everyone votes; the central rule may respond
differently to different sets of the same size. District ties follow the specified quota.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes choosing
an election outcome. The two-tier popular-support criterion is defined here. -/
def support {I : Type*} [Fintype I] (n k : I → ℕ) (f : Finset I → Bool) (v : I → ℕ) :=
  if f (univ.filter fun i => k i ≤ v i) then ∑ i, v i else ∑ i, (n i - v i)

/-- **Best possible popular-support guarantee under coarsened district reports.** Assume
$1≤k_i≤n_i$ in every district. At a verdict set $S$, write $Y_S$ for the sum of yes quotas
inside $S$ and $N_S$ for the sum outside $S$ of $n_i-k_i+1$, the number needed to force
no. The largest guarantee that can hold for every individual profile is
$K=\min_S\max(Y_S,N_S)$. A central rule attains it exactly when at every verdict it
selects a side whose bound reaches $K$. In particular one may choose the larger bound
with arbitrary ties, but at a nonbinding verdict even the smaller bound may be selected.
Natural subtraction in the no counts denotes the nonnegative difference. The guarantee
is witnessed by an actual profile for every rule, not just a formal bound on verdicts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
rules. The verdict-only optimal guarantee and the full freedom in the rule are proved here. -/
theorem rules {I : Type*} [Fintype I] [DecidableEq I] (n k : I → ℕ) (lo : ∀ i, 0 < k i)
    (hi : ∀ i, k i ≤ n i) :
    let U := (univ : Finset (Finset I))
    let Y := fun S : Finset I => ∑ i, if i ∈ S then k i else 0
    let N := fun S : Finset I => ∑ i, if i ∈ S then 0 else n i + 1 - k i
    let worst := fun (f : Finset I → Bool) =>
      U.inf' univ_nonempty (fun S => if f S then Y S else N S)
    let K := U.inf' univ_nonempty (fun S => max (Y S) (N S))
    (∀ f, IsLeast {z | ∃ v : I → ℕ, (∀ i, v i ≤ n i) ∧ support n k f v=z} (worst f)) ∧
      IsGreatest {z | ∃ f, worst f=z} K ∧
      ∀ f, worst f=K ↔ ∀ S, if f S then K ≤ Y S else K ≤ N S := by
  classical
  intro U Y N worst K
  have lw f S : worst f ≤ (if f S then Y S else N S) := inf'_le _ (mem_univ S)
  have floor S : K ≤ max (Y S) (N S) := inf'_le _ (mem_univ S)
  have attain f S : ∃ x : I → ℕ, (∀ i, x i ≤ n i) ∧ support n k f x=(if f S then Y S else N S) := by
    let x := fun i => if i ∈ S then (if f S then k i else n i) else (if f S then 0 else k i - 1)
    have bound i : x i ≤ n i := by
      have z := hi i; dsimp [x]; split_ifs <;> omega
    have report : univ.filter (fun i => k i ≤ x i)=S := by
      ext i; simp only [mem_filter, mem_univ, true_and]; have z := hi i; have l := lo i
      dsimp [x]; split_ifs <;> grind
    refine ⟨x, bound, ?_⟩; dsimp only [support]; rw [report]; split_ifs with yes
    · dsimp [x, Y]; simp [yes]
    · dsimp [x, N]; apply sum_congr rfl; intro i _
      have l := lo i; have z := hi i; by_cases m : i ∈ S <;> simp [m, yes]; omega
  have best f : worst f ≤ K := by
    obtain ⟨S, _, v⟩ := exists_mem_eq_inf' (s := U) univ_nonempty (fun S => max (Y S) (N S))
    change K=max (Y S) (N S) at v; rw [v]; have z := lw f S; split_ifs at z <;> grind
  have eq f : worst f=K ↔ ∀ S, if f S then K ≤ Y S else K ≤ N S := by
    constructor
    · intro same S; have z := lw f S; rw [same] at z; split_ifs at * <;> assumption
    · intro all; apply le_antisymm (best f); apply le_inf'; intro S _; have v := all S
      split_ifs at * <;> assumption
  refine ⟨?_, ?_, eq⟩
  · intro f
    obtain ⟨S, _, v⟩ := exists_mem_eq_inf' (s := U) univ_nonempty
      (fun S => if f S then Y S else N S)
    obtain ⟨x, bound, hit⟩ := attain f S
    refine ⟨⟨x, bound, hit.trans v.symm⟩, ?_⟩; rintro _ ⟨y, bound, rfl⟩
    let A := univ.filter fun i => k i ≤ y i
    have z := lw f A; dsimp only [support]; change _ ≤ if f A then _ else _
    split_ifs at z ⊢ with yes
    · apply z.trans; apply sum_le_sum; intro i _
      dsimp [A]; simp; split_ifs <;> omega
    · apply z.trans; apply sum_le_sum; intro i _
      have l := lo i; have u := hi i; have q := bound i
      dsimp [A]; simp; split_ifs <;> omega
  · let f := fun S => decide (N S ≤ Y S)
    refine ⟨⟨f, (eq f).2 ?_⟩, by rintro _ ⟨g, rfl⟩; exact best g⟩
    intro S; dsimp [f]; split_ifs <;> grind [floor S]

end MathlibExt.GameTheory.DelegateSupportGuarantee
