/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Priority retention in capped hash buckets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and the static dictionary construction, pp. 64, 66–67. Vadhan
analyzes collision-free static storage using a union bound. Here collisions are allowed and a
priority rule determines which keys remain accessible; exact counts use full independence.
-/

@[expose] public section
namespace MathlibExt.Probability.PriorityBucketHitLaws
open Finset
variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

/-- **Priority hit.** The queried key has a specified set of higher-ranked rivals and its
own bucket. It is retained precisely when fewer than the capacity many rivals choose that
bucket. Lower-ranked keys cannot displace it. A zero-capacity bucket retains nothing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and the static dictionary construction, pp. 64, 66–67. Vadhan's
dictionary tries to avoid every collision. This predicate instead tolerates collisions and
preserves a priority order. -/
def Hit (H : Finset I) (c : ℕ) (h : I → B) (b : B) := #{i ∈ H | h i=b} < c

open Classical in
/-- **Count with a fixed set of colliders.** For a finite uniform hash table, fix the
queried bucket and specify exactly which of the higher-priority keys share it. Those keys
have one choice, the other higher-priority keys have $q-1$ choices, and every irrelevant
key has all $q$ choices. This count uses a fully independent table, not just independent
pairs of outputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and the static dictionary construction, pp. 64, 66–67. The static
dictionary bound in the source controls any pair collision. The exact fiber count for the
priority rule is proved here. -/
theorem pattern (H T : Finset I) (sub : T ⊆ H) (b : B) :
    #{h : I → B | H.filter (fun i ↦ h i=b) = T} =
      (Fintype.card B-1)^(H.card-T.card) * (Fintype.card B)^(Fintype.card I-H.card) := by
  classical
  let q := Fintype.card B
  let A := fun i ↦ if i ∈ T then ({b} : Finset B) else if i ∈ H then univ.erase b else univ
  have eq : univ.filter (fun h : I → B ↦ H.filter (fun i ↦ h i=b) = T) = Fintype.piFinset A := by
    ext h; simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]; constructor
    · intro e i; have same := congrArg (i ∈ ·) e
      simp only [mem_filter] at same; by_cases t : i ∈ T <;> by_cases u : i ∈ H <;> simp_all [A]
    · intro e; ext i; have v := e i; by_cases t : i ∈ T
      · have u := sub t; simp_all [A]
      · by_cases u : i ∈ H <;> simp_all [A]
  rw [eq,Fintype.card_piFinset]
  have one : ∏ i ∈ T, (A i).card = 1 := prod_eq_one fun i hi ↦ by simp [A,hi]
  have exc : ∏ i ∈ H \ T, (A i).card = (q-1)^(H.card-T.card) := by
    rw [prod_congr rfl (fun i hi ↦ show (A i).card=q-1 by
      simp [A,q,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]),
      prod_const,card_sdiff_of_subset sub]
  have free : ∏ i ∈ Hᶜ, (A i).card = q^(Fintype.card I-H.card) := by
    rw [prod_congr rfl (fun i hi ↦ show (A i).card=q by
      have no := mem_compl.mp hi; have nt : i ∉ T := fun t ↦ no (sub t)
      simp [A,q,no,nt]),prod_const,card_compl]
  rw [← prod_mul_prod_compl H,← prod_sdiff (f := fun i ↦ (A i).card) sub,one,exc,free,mul_one]

open Classical in
/-- **Exact finite hit law at a given priority rank.** For a finite uniform table and fixed
query bucket, count all maps on the other keys that retain the query at capacity $c$. The
binomial sum counts up to $c-1$ higher-ranked colliders. A separate fresh query hash can be
conditioned on any bucket, since this count is independent of its label. This includes the
one-bucket case, the empty rival set, and capacity zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and the static dictionary construction, pp. 64, 66–67. The source
uses pairwise independence for a bound on a collision-free dictionary. Here the entire priority
distribution is counted under fully independent hashing. -/
theorem retained (H : Finset I) (b : B) (c : ℕ) :
    let q := Fintype.card B; let n := H.card
    #{h : I → B | Hit H c h b} =
      (∑ k ∈ range (n+1), if k<c then n.choose k*(q-1)^(n-k) else 0) * q^(Fintype.card I-n) := by
  classical
  intro q n; let T := fun h : I → B ↦ H.filter (fun i ↦ h i=b)
  have maps : ∀ h ∈ (univ : Finset (I → B)), T h ∈ H.powerset :=
    fun h _ ↦ mem_powerset.mpr (filter_subset ..)
  rw [card_filter,← sum_fiberwise_of_maps_to maps (fun h ↦ if Hit H c h b then (1:ℕ) else 0)]
  have fiber (S : Finset I) (s : S ∈ H.powerset) :
      (∑ h with T h=S, if Hit H c h b then (1:ℕ) else 0) =
        (if S.card<c then (q-1)^(n-S.card) else 0)*q^(Fintype.card I-n) := by
    have e h (eh : h ∈ univ.filter (fun h ↦ T h=S)) : Hit H c h b ↔ S.card<c := by
      unfold Hit; change (T h).card<c ↔ _; rw [(mem_filter.mp eh).2]
    rw [sum_congr rfl fun h eh ↦ if_congr (e h eh) rfl rfl,sum_const]
    change #{h : I → B | H.filter (fun i ↦ h i=b)=S} • _ = _
    rw [pattern H S (mem_powerset.mp s) b]; by_cases k : S.card<c <;> simp [k,n,q]
  rw [sum_congr rfl fiber,← sum_mul,
    sum_powerset_apply_card (fun j ↦ if j<c then (q-1)^(n-j) else 0)]
  congr 1; apply sum_congr rfl; intro k _; by_cases le : k<c <;> simp [le,n]

open Classical in
/-- **Weighted hit total over all tables.** For finitely many queries with natural-number
weights, score a table by summing the weights of the retained queries. The total of this
score over all tables (a sum over every map, without dividing by the number of maps) equals
the sum over queries of the weight times the number of tables that retain that query. The
individual hit events may share the same entire table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and the static dictionary construction, pp. 64, 66–67. This
weighted table score is derived from the static dictionary model; it is not an independence claim
about query hits. -/
theorem weighted {J : Type*} [Fintype J] (H : J → Finset I) (b : J → B) (c : J → ℕ) (w : J → ℕ) :
    (∑ h : I → B, ∑ j, if Hit (H j) (c j) h (b j) then w j else 0) =
      ∑ j, w j * #{h : I → B | Hit (H j) (c j) h (b j)} := by
  rw [sum_comm]; apply sum_congr rfl; intro j _; rw [← sum_filter,sum_const]; simp [mul_comm]

end MathlibExt.Probability.PriorityBucketHitLaws
