/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions
public import Mathlib.Data.Set.Card
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectLeeForms
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Abel

/-!
# Lee's count of double-perfect partitions

For $n \ge 4$ the number of double-perfect partitions of $n$ of order $1$ is $f(n-1)$, the number
of ordered factorizations of $n - 1$ into factors greater than $1$, unless $n \equiv 1 \pmod 4$, in
which case it is $f(n-1) - f((n-1)/4)$ (`MetaMathlibExt.doublePerfect_ncard`).

The proof follows Munagi's. MacMahon's map `perfectPartitionOfFactorization` sends the ordered
factorizations of $n - 1$ into factors at least $2$ bijectively onto the perfect partitions of
$n - 2$; its surjectivity is `exists_factorization_of_perfect`. By Proposition 2
(`isDoublePerfect_one_iff`), the double-perfect partitions of $n$ of order $1$ are the perfect
partitions $\beta$ of $n - 2$ with one part $1$, with two parts $1$ added, and those without a
part $2$, with a part $2$ added. A factorization $a_1 \cdots a_k$ gives the first kind when
$a_1 = 2$ and the second when $a_1 \ne 2$. Two factorizations give the same double-perfect
partition only when they are $2 \cdot 2 \cdot a_3 \cdots a_k$ and $4 \cdot a_3 \cdots a_k$;
there are $f((n-1)/4)$ such pairs when $4$ divides $n - 1$ and none otherwise.

## Main results

* `doublePerfect_ncard`: Lee's count of double-perfect partitions.

## Supporting lemmas

* `perfectPartitionOfFactorization_append_singleton`: appending a factor $b$ adds $b - 1$ parts
  equal to the product of the earlier factors.
* `isPerfectPartition_perfectPartitionOfFactorization`: MacMahon's partition of an ordered
  factorization into factors at least $2$ is a perfect partition of the product minus $1$.
* `count_one_perfectPartitionOfFactorization_cons`: a first factor at least $2$ is one more than
  the number of parts $1$.
* `perfectPartitionOfFactorization_inj`: MacMahon's map is injective on factorizations into
  factors at least $2$.
* `finite_and_ncard_factorizations`: the ordered factorizations of $m$ into factors at least $2$
  form a finite set with $f(m)$ elements.
* `doublePerfect_ncard_three_one`: the double-perfect partitions of $3$ and of $1$ of order $1$,
  which show that the hypothesis $n \ge 4$ is needed.

## Implementation notes

Adding parts equal to one more than the total to a perfect partition keeps it perfect. This
module proves it by the argument of the private `perfect_add_replicate` of
`MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions`, a module synced from Formal-Math.

## References

* Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
  Article A109: display (1) (MacMahon's bijection, p. 2), Theorem 1 (Lee, p. 3), Proposition 2
  (p. 4) and the proof of Theorem 1 (p. 6). https://math.colgate.edu/~integers/z109/z109.pdf
-/

namespace MetaMathlibExt

@[expose] public section

-- Appending a factor `b` to an ordered factorization adds `b - 1` parts equal to the product of
-- the earlier factors to MacMahon's partition.
theorem perfectPartitionOfFactorization_append_singleton (as : List ℕ) (b : ℕ) :
    perfectPartitionOfFactorization (as ++ [b]) =
      perfectPartitionOfFactorization as + Multiset.replicate (b - 1) as.prod := by
  induction as with
  | nil => simp [perfectPartitionOfFactorization]
  | cons a as ih =>
    simp only [List.cons_append, perfectPartitionOfFactorization, ih, Multiset.map_add,
      Multiset.map_replicate, List.prod_cons, add_assoc]

private theorem sum_le_sum_of_le' {s l : Multiset ℕ} (h : s ≤ l) : s.sum ≤ l.sum := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp

-- Adding parts equal to one more than the total to a perfect partition keeps it perfect: the
-- argument of the private `perfect_add_replicate` of `DoublePerfectPartitions`.
private theorem perfect_add_replicate_total {d : ℕ} {β : Multiset ℕ}
    (hd : 0 < d) (hβ : IsPerfectPartition (d - 1) β) (m : ℕ) :
    IsPerfectPartition (d - 1 + m * d) (β + Multiset.replicate m d) := by
  rw [isPerfectPartition_iff_existsUnique] at hβ ⊢
  obtain ⟨hβsum, hβuniq⟩ := hβ
  refine ⟨by simp [hβsum, Multiset.sum_replicate], ?_⟩
  intro k hk
  have hq : k / d ≤ m := by
    apply Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr ?_)
    rw [Nat.succ_mul]
    omega
  obtain ⟨s, ⟨hs, hssum⟩, huniq⟩ := hβuniq (k % d) (by have := Nat.mod_lt k hd; omega)
  refine ⟨s + Multiset.replicate (k / d) d, ⟨add_le_add hs (Multiset.replicate_mono d hq), ?_⟩,
    ?_⟩
  · rw [Multiset.sum_add, hssum, Multiset.sum_replicate, Nat.nsmul_eq_mul, mul_comm]
    exact Nat.mod_add_div k d
  · rintro t ⟨ht, htsum⟩
    obtain ⟨j, _, hj⟩ := Multiset.le_replicate_iff.mp (tsub_le_iff_left.mpr ht)
    have hsmall : (t ∩ β).sum < d := by
      have := sum_le_sum_of_le' (Multiset.inter_le_right : t ∩ β ≤ β)
      omega
    have hdecomp : (t ∩ β).sum + j * d = k := by
      calc
        _ = (t ∩ β + (t - β)).sum := by
          rw [Multiset.sum_add, hj, Multiset.sum_replicate, Nat.nsmul_eq_mul]
        _ = k := by rw [add_comm, Multiset.sub_add_inter, htsum]
    have hrem : (t ∩ β).sum = k % d := by
      rw [← hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsmall]
    have hquot : j = k / d := by
      rw [← hdecomp, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hsmall, zero_add]
    rw [← Multiset.sub_add_inter t β, hj, hquot, huniq _ ⟨Multiset.inter_le_right, hrem⟩, add_comm]

private theorem prod_pos_of_two_le {as : List ℕ} (has : ∀ a ∈ as, 2 ≤ a) : 0 < as.prod :=
  List.prod_pos fun a ha => by have := has a ha; omega

-- MacMahon's partition of an ordered factorization into factors at least `2` is a perfect
-- partition of the product minus one (MacMahon's bijection, display (1) of Munagi's paper).
theorem isPerfectPartition_perfectPartitionOfFactorization (as : List ℕ)
    (has : ∀ a ∈ as, 2 ≤ a) :
    IsPerfectPartition (as.prod - 1) (perfectPartitionOfFactorization as) := by
  induction as using List.reverseRecOn with
  | nil => simp [IsPerfectPartition, perfectPartitionOfFactorization]
  | append_singleton as b ih =>
    have hb : 2 ≤ b := has b (by simp)
    have has' : ∀ a ∈ as, 2 ≤ a := fun a ha => has a (by simp [ha])
    have hpos := prod_pos_of_two_le has'
    have h := perfect_add_replicate_total hpos (ih has') (b - 1)
    rw [perfectPartitionOfFactorization_append_singleton, List.prod_append, List.prod_singleton]
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h ⊢
    have hn : as.prod * (c + 1) - 1 = as.prod - 1 + c * as.prod := by
      rw [Nat.mul_succ, mul_comm as.prod c]
      omega
    rw [hn]
    exact h

-- If the first factor of a factorization is at least `2`, it is one more than the number of parts
-- `1` of its MacMahon partition.
theorem count_one_perfectPartitionOfFactorization_cons (b : ℕ) (hb : 2 ≤ b) (bs : List ℕ) :
    (perfectPartitionOfFactorization (b :: bs)).count 1 = b - 1 := by
  simp only [perfectPartitionOfFactorization, Multiset.count_add, Multiset.count_replicate_self]
  have hnone : ((perfectPartitionOfFactorization bs).map (b * ·)).count 1 = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro hmem
    obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp hmem
    rcases x with _ | x
    · simp at hx
    · have hle : 2 ≤ b * (x + 1) := by
        rw [mul_add, mul_one]
        exact le_add_left hb
      omega
  rw [hnone, add_zero]

-- MacMahon's map is injective on ordered factorizations into factors at least `2`.
theorem perfectPartitionOfFactorization_inj {as bs : List ℕ} (has : ∀ a ∈ as, 2 ≤ a)
    (hbs : ∀ b ∈ bs, 2 ≤ b)
    (h : perfectPartitionOfFactorization as = perfectPartitionOfFactorization bs) : as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hc := congrArg (Multiset.count 1) h
      rw [count_one_perfectPartitionOfFactorization_cons b (hbs b (by simp)) bs] at hc
      have := hbs b (by simp)
      simp [perfectPartitionOfFactorization] at hc
      omega
  | cons a as ih =>
    cases bs with
    | nil =>
      have hc := congrArg (Multiset.count 1) h
      rw [count_one_perfectPartitionOfFactorization_cons a (has a (by simp)) as] at hc
      have := has a (by simp)
      simp [perfectPartitionOfFactorization] at hc
      omega
    | cons b bs =>
      have ha := has a (by simp)
      have hb := hbs b (by simp)
      have hc := congrArg (Multiset.count 1) h
      rw [count_one_perfectPartitionOfFactorization_cons a ha,
        count_one_perfectPartitionOfFactorization_cons b hb] at hc
      obtain rfl : a = b := by omega
      simp only [perfectPartitionOfFactorization] at h
      have hmap := add_left_cancel h
      have hinj : Function.Injective (a * ·) := fun x y hxy => by
        have : a * x = a * y := hxy
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      rw [ih (fun x hx => has x (by simp [hx])) (fun x hx => hbs x (by simp [hx]))
        (Multiset.map_injective hinj hmap)]

-- The ordered factorizations of `m` into factors at least `2` form a finite set with
-- `orderedFactorizationCount m` elements.
theorem finite_and_ncard_factorizations (m : ℕ) :
    {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m}.Finite ∧
      {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m}.ncard = orderedFactorizationCount m := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · have hset : {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = 0} = ∅ := by
          ext as
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro has hprod
          have := prod_pos_of_two_le has
          omega
        rw [hset]
        exact ⟨Set.finite_empty, by simp [orderedFactorizationCount_small.1]⟩
      · have hset : {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = 1} = {[]} := by
          ext as
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨has, hprod⟩
            cases as with
            | nil => rfl
            | cons a t =>
              have ha := has a (by simp)
              have ht := prod_pos_of_two_le (as := t) fun x hx => has x (List.mem_cons_of_mem a hx)
              rw [List.prod_cons] at hprod
              have : 2 ≤ a * t.prod := le_trans ha (Nat.le_mul_of_pos_right a ht)
              omega
          · rintro rfl
            simp
        rw [hset]
        exact ⟨Set.finite_singleton _, by simp [orderedFactorizationCount_small.2.1]⟩
    · have hfin : ∀ d < m, {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = d}.Finite :=
        fun d hd => (ih d hd).1
      let F : ℕ → Finset (List ℕ) := fun d =>
        if h : d < m then (hfin d h).toFinset.image (List.cons (m / d)) else ∅
      have hF : ∀ d (hd : d ∈ m.properDivisors),
          F d = (hfin d (Nat.mem_properDivisors.mp hd).2).toFinset.image (List.cons (m / d)) := by
        intro d hd
        simp only [F]
        split_ifs with h
        · rfl
        · exact absurd (Nat.mem_properDivisors.mp hd).2 h
      have hset : {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m} =
          ↑(m.properDivisors.biUnion F) := by
        ext as
        simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
          exists_prop]
        constructor
        · rintro ⟨has, hprod⟩
          cases as with
          | nil =>
            simp only [List.prod_nil] at hprod
            omega
          | cons a t =>
            have ha := has a (by simp)
            have ht : ∀ x ∈ t, 2 ≤ x := fun x hx => has x (by simp [hx])
            have htpos := prod_pos_of_two_le ht
            rw [List.prod_cons] at hprod
            have hlt : t.prod < m := by
              have : 2 * t.prod ≤ a * t.prod := Nat.mul_le_mul_right _ ha
              omega
            have hd : t.prod ∈ m.properDivisors :=
              Nat.mem_properDivisors.mpr ⟨⟨a, by rw [← hprod, mul_comm]⟩, hlt⟩
            refine ⟨t.prod, hd, ?_⟩
            rw [hF _ hd, Finset.mem_image]
            refine ⟨t, (Set.Finite.mem_toFinset _).mpr ⟨ht, rfl⟩, ?_⟩
            rw [← hprod, Nat.mul_div_cancel _ htpos]
        · rintro ⟨d, hd, hmem⟩
          obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
          rw [hF _ hd, Finset.mem_image] at hmem
          obtain ⟨t, htmem, rfl⟩ := hmem
          obtain ⟨ht, htprod⟩ := (Set.Finite.mem_toFinset _).mp htmem
          obtain ⟨k, hk⟩ := hdvd
          have hd0 : 0 < d := by
            rcases Nat.eq_zero_or_pos d with rfl | h
            · simp at hk
              omega
            · exact h
          have hk2 : 2 ≤ k := by
            rcases k with _ | _ | k
            · simp at hk
              omega
            · simp at hk
              omega
            · omega
          have hmd : m / d = k := by rw [hk, Nat.mul_div_cancel_left _ hd0]
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact ht x hx
          · rw [List.prod_cons, htprod, hmd, hk, mul_comm]
      refine ⟨hset ▸ Finset.finite_toSet _, ?_⟩
      rw [hset, Set.ncard_coe_finset, Finset.card_biUnion, orderedFactorizationCount_eq_sum hm]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdlt := (Nat.mem_properDivisors.mp hd).2
        rw [hF d hd, Finset.card_image_of_injective _ (List.cons_injective),
          ← Set.ncard_eq_toFinset_card _ (hfin d hdlt), (ih d hdlt).2]
      · intro d hd d' hd' hne
        rw [Function.onFun, Finset.disjoint_left]
        intro as h1 h2
        rw [hF d hd, Finset.mem_image] at h1
        rw [hF d' hd', Finset.mem_image] at h2
        obtain ⟨t, ht, rfl⟩ := h1
        obtain ⟨t', ht', heq⟩ := h2
        obtain ⟨_, htp⟩ := (Set.Finite.mem_toFinset _).mp ht
        obtain ⟨_, htp'⟩ := (Set.Finite.mem_toFinset _).mp ht'
        have : t' = t := (List.cons_eq_cons.mp heq).2
        exact hne (htp ▸ htp' ▸ congrArg List.prod this.symm)

-- The ordered factorizations of `m` into factors at least `2` that begin with two factors `2`
-- correspond to the ordered factorizations of `m / 4` when `4` divides `m`; otherwise there are
-- none.
private theorem ncard_factorizations_inter_two_two (m : ℕ) :
    ({as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m} ∩ {as | ∃ t, as = 2 :: 2 :: t}).ncard =
      if 4 ∣ m then orderedFactorizationCount (m / 4) else 0 := by
  split_ifs with h4
  · have hset : {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m} ∩ {as | ∃ t, as = 2 :: 2 :: t} =
        (fun t => 2 :: 2 :: t) '' {t : List ℕ | (∀ a ∈ t, 2 ≤ a) ∧ t.prod = m / 4} := by
      ext as
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨has, hprod⟩, t, rfl⟩
        refine ⟨t, ⟨fun x hx => has x (by simp [hx]), ?_⟩, rfl⟩
        simp only [List.prod_cons] at hprod
        omega
      · rintro ⟨t, ⟨ht, htprod⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, t, rfl⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact le_rfl
          · exact le_rfl
          · exact ht x hx
        · simp only [List.prod_cons, htprod]
          omega
    rw [hset, Set.ncard_image_of_injective _ (fun t t' h => by simpa using h),
      (finite_and_ncard_factorizations _).2]
  · have hset : {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m} ∩ {as | ∃ t, as = 2 :: 2 :: t} =
        ∅ := by
      ext as
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro ⟨_, hprod⟩ ⟨t, rfl⟩
      simp only [List.prod_cons] at hprod
      exact h4 ⟨t.prod, by omega⟩
    rw [hset, Set.ncard_empty]

-- If adding `1, 1` to MacMahon's partition of a factorization that begins with `2`, and adding
-- `2` to that of a nonempty factorization that does not, give the same partition, then the first
-- factorization begins with `2, 2`.
private theorem exists_eq_two_two_of_add_eq {as bs : List ℕ} (has : ∀ a ∈ as, 2 ≤ a)
    (hbs : ∀ b ∈ bs, 2 ≤ b) (ha : as.head? = some 2) (hb : bs.head? ≠ some 2) (hbne : bs ≠ [])
    (h : perfectPartitionOfFactorization as + {1, 1} =
      perfectPartitionOfFactorization bs + {2}) :
    ∃ t, as = 2 :: 2 :: t := by
  obtain ⟨t, rfl⟩ : ∃ t, as = 2 :: t := by
    cases as with
    | nil => simp at ha
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      exact ⟨t, by rw [ha]⟩
  obtain ⟨b, u, rfl⟩ : ∃ b u, bs = b :: u := by
    cases bs with
    | nil => exact absurd rfl hbne
    | cons b u => exact ⟨b, u, rfl⟩
  have hb2 : b ≠ 2 := fun h => hb (by simp [h])
  have hb' : 2 ≤ b := hbs b (by simp)
  have h1 := congrArg (Multiset.count 1) h
  rw [Multiset.count_add, Multiset.count_add,
    count_one_perfectPartitionOfFactorization_cons 2 le_rfl t,
    count_one_perfectPartitionOfFactorization_cons b hb' u] at h1
  have h11 : ({1, 1} : Multiset ℕ).count 1 = 2 := by decide
  have h12 : ({2} : Multiset ℕ).count 1 = 0 := by decide
  rw [h11, h12] at h1
  obtain rfl : b = 4 := by omega
  have h2 := congrArg (Multiset.count 2) h
  simp only [perfectPartitionOfFactorization, Multiset.count_add] at h2
  have hc1 : ((perfectPartitionOfFactorization t).map (2 * ·)).count 2 =
      (perfectPartitionOfFactorization t).count 1 := by
    have hinj : Function.Injective (2 * · : ℕ → ℕ) := fun x y hxy => by
      have : 2 * x = 2 * y := hxy
      omega
    simpa using Multiset.count_map_eq_count' (2 * ·) (perfectPartitionOfFactorization t) hinj 1
  have hc4 : ((perfectPartitionOfFactorization u).map (4 * ·)).count 2 = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro hmem
    obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp hmem
    omega
  have hr1 : (Multiset.replicate (2 - 1) 1 : Multiset ℕ).count 2 = 0 := by decide
  have hr3 : (Multiset.replicate (4 - 1) 1 : Multiset ℕ).count 2 = 0 := by decide
  have h21 : ({1, 1} : Multiset ℕ).count 2 = 0 := by decide
  have h22 : ({2} : Multiset ℕ).count 2 = 1 := by decide
  rw [hc1, hc4, hr1, hr3, h21, h22] at h2
  cases t with
  | nil => simp [perfectPartitionOfFactorization] at h2
  | cons c w =>
    have hc := has c (by simp)
    rw [count_one_perfectPartitionOfFactorization_cons c hc w] at h2
    obtain rfl : c = 2 := by omega
    exact ⟨w, rfl⟩

-- For `n ≥ 4`, MacMahon's partition of an ordered factorization of `n - 1` into factors at least
-- `2`, with `1, 1` added when the first factor is `2` and `2` added otherwise, is a double-perfect
-- partition of `n` of order `1` (Proposition 2 of Munagi's paper).
private theorem isDoublePerfect_one_of_factorization {n : ℕ} (hn : 4 ≤ n) {as : List ℕ}
    (has : ∀ a ∈ as, 2 ≤ a) (hprod : as.prod = n - 1) :
    IsDoublePerfectOfOrder 1 n
      (if as.head? = some 2 then perfectPartitionOfFactorization as + {1, 1}
        else perfectPartitionOfFactorization as + {2}) := by
  have hβ := isPerfectPartition_perfectPartitionOfFactorization as has
  rw [hprod, show n - 1 - 1 = n - 2 by omega] at hβ
  rw [isDoublePerfect_one_iff n (by omega)]
  refine ⟨_, hβ, ?_⟩
  cases as with
  | nil =>
    simp only [List.prod_nil] at hprod
    omega
  | cons a t =>
    by_cases ha : a = 2
    · subst ha
      left
      exact ⟨count_one_perfectPartitionOfFactorization_cons 2 le_rfl t, by simp⟩
    · right
      have ha3 : 3 ≤ a := by
        have := has a (by simp)
        omega
      refine ⟨?_, by simp [ha]⟩
      intro hmem
      simp only [perfectPartitionOfFactorization, Multiset.mem_add, Multiset.mem_replicate,
        Multiset.mem_map] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨x, _, hx⟩
      · omega
      · rcases x with _ | x
        · simp at hx
        · have : 3 ≤ a * (x + 1) := le_trans ha3 (Nat.le_mul_of_pos_right a (Nat.succ_pos x))
          omega

/-- **Lee's count of double-perfect partitions.** Let $f(m)$ be the number of ordered
factorizations of $m$ into factors greater than $1$, with $f(0) = 0$ and $f(1) = 1$. For every
$n \ge 4$, the number $d(n)$ of double-perfect partitions of $n$ of order $1$ is $f(n-1)$ unless
$n \equiv 1 \pmod 4$, in which case $d(n) = f(n-1) - f((n-1)/4)$.

The hypothesis $n \ge 4$ is needed: for $n = 3$ both perfect partitions $(1^3)$ and $(1, 2)$ are
double-perfect of order $1$ while $f(2) = 1$, and for $n = 1$ the partition $(1)$ is
double-perfect of order $1$ while $f(0) = 0$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 1 (Lee), display (4) (`integers-2025-A109-thm-1`), on p. 3, where it is stated
for every positive integer $n$, with its proof on p. 6; the examples for $n = 3$ and $n = 1$, which
show that the hypothesis $n \ge 4$ is needed, are derived here. -/
theorem doublePerfect_ncard (n : ℕ) (hn : 4 ≤ n) :
    ({l | IsDoublePerfectOfOrder 1 n l}.ncard : ℤ) =
      if n % 4 = 1 then
        (orderedFactorizationCount (n - 1) : ℤ) - orderedFactorizationCount ((n - 1) / 4)
      else orderedFactorizationCount (n - 1) := by
  classical
  let S : Set (List ℕ) := {as | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = n - 1}
  let H : Set (List ℕ) := {as | ∃ t, as = 2 :: 2 :: t}
  let Φ : List ℕ → Multiset ℕ := fun as =>
    if as.head? = some 2 then perfectPartitionOfFactorization as + {1, 1}
    else perfectPartitionOfFactorization as + {2}
  have hD : {l | IsDoublePerfectOfOrder 1 n l} = Φ '' (S \ H) := by
    ext l
    constructor
    · intro hl
      obtain ⟨β, hβ, hform⟩ := (isDoublePerfect_one_iff n (by omega) l).mp hl
      obtain ⟨as, has, hprod, rfl⟩ := exists_factorization_of_perfect _ _ hβ
      have hprod' : as.prod = n - 1 := by omega
      rcases hform with ⟨hc1, rfl⟩ | ⟨h2, rfl⟩
      · cases as with
        | nil => simp [perfectPartitionOfFactorization] at hc1
        | cons a t =>
          have ha : a = 2 := by
            have := count_one_perfectPartitionOfFactorization_cons a (has a (by simp)) t
            omega
          subst ha
          by_cases ht : ∃ u, t = 2 :: u
          · obtain ⟨u, rfl⟩ := ht
            refine ⟨4 :: u, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · exact has x (by simp [hx])
            · simp only [List.prod_cons] at hprod' ⊢
              omega
            · rintro ⟨w, hw⟩
              simp at hw
            · have hmap : (perfectPartitionOfFactorization u).map (fun x => 2 * (2 * x)) =
                  (perfectPartitionOfFactorization u).map (fun x => 4 * x) :=
                Multiset.map_congr rfl fun x _ => by omega
              have h11 : ({1, 1} : Multiset ℕ) = Multiset.replicate 1 1 + Multiset.replicate 1 1 :=
                by decide
              have h3 : Multiset.replicate (4 - 1) 1 =
                  Multiset.replicate 1 1 + (Multiset.replicate 1 1 + Multiset.replicate 1 1) := by
                decide
              have h2' : ({2} : Multiset ℕ) = Multiset.replicate 1 2 := by decide
              simp only [Φ, List.head?_cons, Option.some.injEq, show (4 : ℕ) ≠ 2 by decide,
                ↓reduceIte, perfectPartitionOfFactorization, Multiset.map_add,
                Multiset.map_replicate, Multiset.map_map, Function.comp_def, hmap, h11, h3, h2',
                show (2 : ℕ) - 1 = 1 by decide, show (2 : ℕ) * 1 = 2 by decide]
              abel
          · refine ⟨2 :: t, ⟨⟨has, hprod'⟩, ?_⟩, ?_⟩
            · rintro ⟨w, hw⟩
              exact ht ⟨w, (List.cons_eq_cons.mp hw).2⟩
            · simp [Φ]
      · refine ⟨as, ⟨⟨has, hprod'⟩, ?_⟩, ?_⟩
        · rintro ⟨w, rfl⟩
          apply h2
          rw [perfectPartitionOfFactorization.eq_2]
          refine Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨1, ?_, rfl⟩))
          rw [← Multiset.count_pos, count_one_perfectPartitionOfFactorization_cons 2 le_rfl w]
          omega
        · have hhead : as.head? ≠ some 2 := by
            intro hh
            cases as with
            | nil => simp at hh
            | cons a t =>
              simp only [List.head?_cons, Option.some.injEq] at hh
              subst hh
              cases t with
              | nil =>
                simp only [List.prod_cons, List.prod_nil] at hprod'
                omega
              | cons b u =>
                apply h2
                have hb := has b (by simp)
                rw [perfectPartitionOfFactorization.eq_2]
                refine Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨1, ?_, rfl⟩))
                rw [← Multiset.count_pos, count_one_perfectPartitionOfFactorization_cons b hb u]
                omega
          simp [Φ, hhead]
    · rintro ⟨as, ⟨⟨has, hprod⟩, _⟩, rfl⟩
      exact isDoublePerfect_one_of_factorization hn has hprod
  have hinj : Set.InjOn Φ (S \ H) := by
    rintro as ⟨⟨has, hprod⟩, hasH⟩ bs ⟨⟨hbs, hprodb⟩, hbsH⟩ h
    have hne : ∀ cs : List ℕ, cs.prod = n - 1 → cs ≠ [] := by
      rintro cs hcs rfl
      simp only [List.prod_nil] at hcs
      omega
    by_cases ha : as.head? = some 2 <;> by_cases hb : bs.head? = some 2 <;>
      simp only [Φ, ha, hb, ↓reduceIte] at h
    · exact perfectPartitionOfFactorization_inj has hbs (add_right_cancel h)
    · exact absurd (exists_eq_two_two_of_add_eq has hbs ha hb (hne bs hprodb) h) hasH
    · exact absurd (exists_eq_two_two_of_add_eq hbs has hb ha (hne as hprod) h.symm) hbsH
    · exact perfectPartitionOfFactorization_inj has hbs (add_right_cancel h)
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard S H
    (finite_and_ncard_factorizations (n - 1)).1
  rw [(finite_and_ncard_factorizations (n - 1)).2, ncard_factorizations_inter_two_two] at hsplit
  rw [hD, hinj.ncard_image]
  have h4 : 4 ∣ n - 1 ↔ n % 4 = 1 := by omega
  by_cases hmod : n % 4 = 1
  · simp only [h4.mpr hmod, hmod, ↓reduceIte] at hsplit ⊢
    omega
  · have hndvd : ¬ 4 ∣ n - 1 := fun h => hmod (h4.mp h)
    simp only [hndvd, hmod, ↓reduceIte] at hsplit ⊢
    omega

private theorem count_mul_le_sum' (l : Multiset ℕ) (a : ℕ) : l.count a * a ≤ l.sum := by
  have h : Multiset.replicate (l.count a) a ≤ l := Multiset.le_count_iff_replicate_le.mp le_rfl
  have := sum_le_sum_of_le' h
  simpa [Multiset.sum_replicate, mul_comm] using this

-- The hypothesis `4 ≤ n` of `doublePerfect_ncard` is needed: the double-perfect partitions of `3`
-- of order `1` are `(1^3)` and `(1, 2)`, while `f(2) = 1`, and the one of `1` is `(1)`, while
-- `f(0) = 0`.
theorem doublePerfect_ncard_three_one :
    {l | IsDoublePerfectOfOrder 1 3 l} = {{1, 1, 1}, {1, 2}} ∧ orderedFactorizationCount 2 = 1 ∧
      {l | IsDoublePerfectOfOrder 1 1 l} = {{1}} ∧ orderedFactorizationCount 0 = 0 := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · ext l
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hl
      have hle : l ≤ {1, 1, 1, 2, 3} := by
        rw [Multiset.le_iff_count]
        intro a
        have hc := count_mul_le_sum' l a
        rw [hl.2.1] at hc
        have h0 : l.count 0 = 0 := Multiset.count_eq_zero.mpr fun h => by
          have := hl.1 0 h
          omega
        rcases Nat.lt_or_ge a 4 with ha | ha
        swap
        · have : l.count a = 0 := by
            by_contra hne
            have : 1 * a ≤ l.count a * a :=
              Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr hne)
            omega
          omega
        obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
        · simp [h0]
        · simp only [mul_one] at hc
          have : ({1, 1, 1, 2, 3} : Multiset ℕ).count 1 = 3 := by decide
          omega
        · have : ({1, 1, 1, 2, 3} : Multiset ℕ).count 2 = 1 := by decide
          omega
        · have : ({1, 1, 1, 2, 3} : Multiset ℕ).count 3 = 1 := by decide
          omega
      have key : ∀ s ∈ ({1, 1, 1, 2, 3} : Multiset ℕ).powerset, IsDoublePerfectOfOrder 1 3 s →
          s = {1, 1, 1} ∨ s = {1, 2} := by
        unfold IsDoublePerfectOfOrder subpartitionCount
        decide
      exact key l (Multiset.mem_powerset.mpr hle) hl
    · rintro (rfl | rfl) <;>
        · unfold IsDoublePerfectOfOrder subpartitionCount
          decide
  · ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hl
      have hle : l ≤ {1} := by
        rw [Multiset.le_iff_count]
        intro a
        have hc := count_mul_le_sum' l a
        rw [hl.2.1] at hc
        have h0 : l.count 0 = 0 := Multiset.count_eq_zero.mpr fun h => by
          have := hl.1 0 h
          omega
        rcases Nat.lt_or_ge a 2 with ha | ha
        swap
        · have : l.count a = 0 := by
            by_contra hne
            have : 1 * a ≤ l.count a * a :=
              Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr hne)
            omega
          omega
        obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
        · simp [h0]
        · simp only [mul_one] at hc
          have : ({1} : Multiset ℕ).count 1 = 1 := by decide
          omega
      have key : ∀ s ∈ ({1} : Multiset ℕ).powerset, IsDoublePerfectOfOrder 1 1 s → s = {1} := by
        unfold IsDoublePerfectOfOrder subpartitionCount
        decide
      exact key l (Multiset.mem_powerset.mpr hle) hl
    · rintro rfl
      unfold IsDoublePerfectOfOrder subpartitionCount
      decide

end

end MetaMathlibExt
