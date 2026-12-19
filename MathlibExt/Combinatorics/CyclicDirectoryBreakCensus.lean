/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Cyclic runs of equal hash addresses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random hash functions and dictionary collisions, pp. 64, 66–67. Vadhan describes
hash tables and collisions. The cyclic adjacency observation and its complete endpoint and ring
counts are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CyclicDirectoryBreakCensus
open Finset
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- **Counts of address paths with an observed break mask.** Begin at one specified
address. Each successive flag requires a departure from or equality with the preceding
address. Sum over all possible previous addresses to count the paths ending at a given one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random hash functions and dictionary collisions, pp. 64, 66–67. Vadhan describes
keys mapped to table addresses. This ordered equality-or-break report is defined here. -/
def paths (o : B) : List Bool → B → ℕ
  | [],b => if b=o then 1 else 0
  | h::T,b => ∑ a,if decide (a≠b)=h then paths o T a else 0

/-- **Exact cyclic and open counts from the number of breaks.** In a finite nonempty
address alphabet of size $q$, let $k$ be the number of required unequal adjacencies along a
prescribed flag sequence. For each starting address, the number of paths with a specified
end, multiplied by $q$, is $(q-1)^k+(q-1)(-1)^k$ if the endpoints agree and
$(q-1)^k-(-1)^k$ otherwise. Summing over starting addresses on the diagonal counts circular
assignments and removes the factor $q$. The empty mask counts one length-zero path per start.
Distinct separated runs may use the same address.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random hash functions and dictionary collisions, pp. 64, 66–67. Vadhan models
random functions and dictionary collisions. The endpoint and ring census from a cyclic collision
report is proved here. -/
theorem census [Nonempty B] (T : List Bool) :
    let q : ℤ := Fintype.card B; let k := T.count true
    (∀ a b : B,q*paths a T b=(q-1)^k+(if a=b then q-1 else -1)*(-1)^k) ∧
      (∑ a : B,(paths a T a : ℤ))=(q-1)^k+(q-1)*(-1)^k := by
  classical
  intro q k
  have count (L : List Bool) (a b : B) : q*paths a L b=(q-1)^L.count true+
      (if a=b then q-1 else -1)*(-1)^L.count true := by
    induction L generalizing b with
    | nil => by_cases e : a=b <;> simp [paths,List.count_nil,e,eq_comm,q]
    | cons h L ih =>
      cases h with
      | false =>
        have eq : paths a (false::L) b=paths a L b := by simp [paths]
        simpa only [eq,List.count_cons_of_ne (by decide : false≠true)] using ih b
      | true =>
        have tot : (∑ j : B,q*(paths a L j : ℤ))=q*(q-1)^L.count true := by
          simp_rw [ih,sum_add_distrib,← sum_mul]; simp only [sum_const,nsmul_eq_mul]
          have split j : (if a=j then q-1 else (-1:ℤ))=(if a=j then q else 0)-1 := by
            split_ifs <;> ring
          simp_rw [split,sum_sub_distrib]; simp [q]
        have all : (paths a (true::L) b : ℤ)+(paths a L b)=∑ j : B,(paths a L j : ℤ) := by
          have s := sum_erase_add univ (paths a L) (mem_univ b)
          have step : paths a (true::L) b=∑ j ∈ univ.erase b,paths a L j := by
            dsimp [paths]; rw [← sum_filter]; congr 1; ext j; simp [ne_comm]
          exact_mod_cast step ▸ s
        rw [List.count_cons_self,pow_succ,pow_succ]; have z := congrArg (q*·) all
        rw [mul_add,mul_sum,tot,ih b] at z; linarith only [z]
  refine ⟨count T,?_⟩; have e := sum_congr (s₁ := (univ : Finset B)) rfl (fun a _ ↦ count T a a)
  simp only [ite_true,sum_const,nsmul_eq_mul,← mul_sum] at e
  have nz : q≠0 := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α := B)).ne'
  exact mul_left_cancel₀ nz e

end MathlibExt.Combinatorics.CyclicDirectoryBreakCensus
