/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectNcard
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectLeeForms
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsTypeADoublePerfectForms
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Number of Type-A double-perfect partitions

For $r \ge 1$ and $N \ge 2(r+1)$, with $M = 2(r+1)$ and $f(m)$ the number of ordered
factorizations of $m$ into factors greater than $1$, the number of Type-A double-perfect
partitions of $N$ of order $r$ is $f(N-r) - f((N-r)/M) - (f(r+1) - 1) f((N-r)/(r+1))$ if
$N \equiv r \pmod M$, $f(N-r) - (f(r+1) - 1) f((N-r)/(r+1))$ if $N \equiv -1 \pmod M$, and
$f(N-r)$ otherwise (`MetaMathlibExt.typeADoublePerfect_ncard`).

The proof follows Munagi's. MacMahon's map `perfectPartitionOfFactorization` sends the ordered
factorizations of $N - r$ into factors at least $2$ bijectively onto the perfect partitions of
$N - r - 1$. By Theorem 2 (`isTypeADoublePerfect_iff`), the Type-A double-perfect partitions of
$N$ of order $r$ are the perfect partitions $\beta$ of $N - r - 1$ with $r$ parts $1$, with $r + 1$
parts $1$ added, and those with a number of parts $1$ other than $r$ and no part $r + 1$, with a
part $r + 1$ added. A factorization $a_1 \cdots a_k$ gives the first kind when $a_1 = r + 1$; it
gives the second kind when $a_1 \ne r + 1$ and no proper prefix $a_1 \cdots a_j$ has product
$r + 1$, and otherwise nothing: these are the $(f(r+1) - 1) f((N-r)/(r+1))$ factorizations
$a_1 \cdots a_j \cdot m$ with $j \ge 2$ and $a_1 \cdots a_j = r + 1$. Two factorizations give the
same partition only when they are $(r+1) \cdot 2 \cdot a_3 \cdots a_k$ and
$2(r+1) \cdot a_3 \cdots a_k$; there are $f((N-r)/M)$ such pairs when $M$ divides $N - r$ and none
otherwise.

## Main results

* `typeADoublePerfect_ncard`: the number of Type-A double-perfect partitions.

## Supporting lemmas

* `mem_perfectPartitionOfFactorization_iff`: a number $c \ge 2$ is a part of MacMahon's partition
  of a factorization into factors at least $2$ exactly when it is the product of a proper prefix
  of the factorization.
* `ncard_factorizations_prefix`: the ordered factorizations of $m$ into factors at least $2$ that
  begin with given factors of product $q$ number $f(m/q)$ if $q$ divides $m$, and none otherwise.
* `ncard_factorizations_inter_mem`: for $2 \le c < m$, the ordered factorizations of $m$ into
  factors at least $2$ that do not begin with $c$ and have $c$ as a part of MacMahon's partition
  number $(f(c) - 1) f(m/c)$ if $c$ divides $m$, and none otherwise.

## Implementation notes

The module builds on MacMahon's bijection as proved for Lee's count:
`isPerfectPartition_perfectPartitionOfFactorization`, `perfectPartitionOfFactorization_inj` and
`finite_and_ncard_factorizations` of
`MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectNcard`,
`exists_factorization_of_perfect` of
`MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectLeeForms`, and
`count_one_perfectPartitionOfFactorization` of
`MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsTypeADoublePerfectForms`.

## References

* Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
  Article A109: display (1) (MacMahon's bijection, p. 2), Theorem 2 (p. 7), and Theorem 3,
  display (18), with its proof (pp. 8–9). https://math.colgate.edu/~integers/z109/z109.pdf
-/

namespace MetaMathlibExt

@[expose] public section

private theorem prod_pos_of_two_le' {as : List ℕ} (has : ∀ a ∈ as, 2 ≤ a) : 0 < as.prod :=
  List.prod_pos fun a ha => by have := has a ha; omega

private theorem two_le_prod_of_ne_nil {as : List ℕ} (has : ∀ a ∈ as, 2 ≤ a) (hne : as ≠ []) :
    2 ≤ as.prod := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha := has a (by simp)
  have ht := prod_pos_of_two_le' fun x hx => has x (List.mem_cons_of_mem a hx)
  rw [List.prod_cons]
  exact le_trans ha (Nat.le_mul_of_pos_right a ht)

-- A factorization into factors at least `2` with product `1` is empty.
private theorem eq_nil_of_prod_eq_one {as : List ℕ} (has : ∀ a ∈ as, 2 ≤ a) (h : as.prod = 1) :
    as = [] := by
  by_contra hne
  have := two_le_prod_of_ne_nil has hne
  omega

-- Two splittings of one factorization into factors at least `2` whose first pieces have the same
-- product are the same splitting: the products of the prefixes strictly increase.
private theorem append_inj_of_prod_eq {u v u' v' : List ℕ} (h2 : ∀ a ∈ u ++ v, 2 ≤ a)
    (h : u ++ v = u' ++ v') (hp : u.prod = u'.prod) : u = u' ∧ v = v' := by
  have h2' : ∀ a ∈ u' ++ v', 2 ≤ a := h ▸ h2
  rcases List.append_eq_append_iff.mp h with ⟨w, hu', hv⟩ | ⟨w, hu, hv'⟩
  · have hw : ∀ a ∈ w, 2 ≤ a := fun a ha => h2' a (by rw [hu']; simp [ha])
    have hpos : 0 < u.prod := prod_pos_of_two_le' fun a ha => h2 a (List.mem_append_left v ha)
    rw [hu', List.prod_append] at hp
    have h1 : w.prod = 1 := by
      have : u.prod * w.prod = u.prod * 1 := by rw [← hp, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hpos this
    rw [eq_nil_of_prod_eq_one hw h1, List.append_nil] at hu'
    rw [eq_nil_of_prod_eq_one hw h1, List.nil_append] at hv
    exact ⟨hu'.symm, hv⟩
  · have hw : ∀ a ∈ w, 2 ≤ a := fun a ha => h2 a (by rw [hu]; simp [ha])
    have hpos : 0 < u'.prod :=
      prod_pos_of_two_le' fun a ha => h2' a (List.mem_append_left v' ha)
    rw [hu, List.prod_append] at hp
    have h1 : w.prod = 1 := by
      have : u'.prod * w.prod = u'.prod * 1 := by rw [hp, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hpos this
    rw [eq_nil_of_prod_eq_one hw h1, List.append_nil] at hu
    rw [eq_nil_of_prod_eq_one hw h1, List.nil_append] at hv'
    exact ⟨hu, hv'.symm⟩

-- The parts of MacMahon's partition of a factorization into factors at least `2` are positive.
private theorem pos_of_mem_perfectPartitionOfFactorization {as : List ℕ}
    (has : ∀ a ∈ as, 2 ≤ a) {x : ℕ} (hx : x ∈ perfectPartitionOfFactorization as) : 0 < x := by
  induction as generalizing x with
  | nil => simp [perfectPartitionOfFactorization] at hx
  | cons a t ih =>
    have ha := has a (by simp)
    simp only [perfectPartitionOfFactorization, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_map] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨y, hy, rfl⟩
    · omega
    · exact Nat.mul_pos (by omega) (ih (fun b hb => has b (by simp [hb])) hy)

-- A factorization that begins with a factor at least `2` has a part `1`.
private theorem one_mem_perfectPartitionOfFactorization_cons {b : ℕ} (hb : 2 ≤ b) (bs : List ℕ) :
    1 ∈ perfectPartitionOfFactorization (b :: bs) := by
  rw [perfectPartitionOfFactorization.eq_2]
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))

-- A number `c ≥ 2` is a part of MacMahon's partition of a factorization into factors at least `2`
-- exactly when it is the product of a proper prefix of the factorization (the parts are `1` and the
-- products `a₁ ⋯ aⱼ` with `j < k`; display (1) of Munagi's paper).
theorem mem_perfectPartitionOfFactorization_iff {as : List ℕ} (has : ∀ a ∈ as, 2 ≤ a) {c : ℕ}
    (hc : 2 ≤ c) :
    c ∈ perfectPartitionOfFactorization as ↔ ∃ u v, as = u ++ v ∧ v ≠ [] ∧ u.prod = c := by
  induction as generalizing c with
  | nil =>
    simp only [perfectPartitionOfFactorization, Multiset.notMem_zero, false_iff, not_exists,
      not_and]
    intro u v h hv _
    exact hv (List.append_eq_nil_iff.mp h.symm).2
  | cons a t ih =>
    have ha : 2 ≤ a := has a (by simp)
    have ht : ∀ x ∈ t, 2 ≤ x := fun x hx => has x (by simp [hx])
    simp only [perfectPartitionOfFactorization, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_map]
    constructor
    · rintro (⟨_, hc1⟩ | ⟨y, hy, rfl⟩)
      · omega
      · by_cases hy1 : y = 1
        · subst hy1
          refine ⟨[a], t, by simp, ?_, by simp⟩
          rintro rfl
          simp [perfectPartitionOfFactorization] at hy
        · have hy0 := pos_of_mem_perfectPartitionOfFactorization ht hy
          obtain ⟨u, v, rfl, hv, hu⟩ := (ih ht (by omega : 2 ≤ y)).mp hy
          exact ⟨a :: u, v, rfl, hv, by simp [hu]⟩
    · rintro ⟨u, v, huv, hv, hu⟩
      right
      cases u with
      | nil =>
        simp only [List.prod_nil] at hu
        omega
      | cons a' u' =>
        simp only [List.cons_append, List.cons.injEq] at huv
        obtain ⟨rfl, rfl⟩ := huv
        simp only [List.prod_cons] at hu
        by_cases hu' : u' = []
        · subst hu'
          obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil hv
          refine ⟨1, ?_, by simpa using hu⟩
          exact one_mem_perfectPartitionOfFactorization_cons (ht b (by simp)) v'
        · have hu'2 := two_le_prod_of_ne_nil (fun x hx => ht x (List.mem_append_left v hx)) hu'
          exact ⟨u'.prod, (ih ht hu'2).mpr ⟨u', v, rfl, hv, rfl⟩, hu⟩

-- The ordered factorizations of `m` into factors at least `2` that begin with given factors at
-- least `2` of product `q` correspond to the ordered factorizations of `m / q` when `q` divides
-- `m`; otherwise there are none.
theorem ncard_factorizations_prefix (p : List ℕ) (hp : ∀ a ∈ p, 2 ≤ a) (m : ℕ) :
    ({as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m} ∩ {as | ∃ t, as = p ++ t}).ncard =
      if p.prod ∣ m then orderedFactorizationCount (m / p.prod) else 0 := by
  have hq := prod_pos_of_two_le' hp
  split_ifs with hdvd
  · have hset : {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m} ∩ {as | ∃ t, as = p ++ t} =
        (p ++ ·) '' {t : List ℕ | (∀ a ∈ t, 2 ≤ a) ∧ t.prod = m / p.prod} := by
      ext as
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨has, hprod⟩, t, rfl⟩
        refine ⟨t, ⟨fun x hx => has x (List.mem_append_right p hx), ?_⟩, rfl⟩
        rw [List.prod_append] at hprod
        rw [← hprod, Nat.mul_div_cancel_left _ hq]
      · rintro ⟨t, ⟨ht, htprod⟩, rfl⟩
        refine ⟨⟨fun x hx => ?_, ?_⟩, t, rfl⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact hp x hx
          · exact ht x hx
        · rw [List.prod_append, htprod, Nat.mul_div_cancel' hdvd]
    rw [hset, Set.ncard_image_of_injective _ (fun x y hxy => List.append_cancel_left hxy),
      (finite_and_ncard_factorizations _).2]
  · have hset : {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m} ∩ {as | ∃ t, as = p ++ t} =
        ∅ := by
      ext as
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro ⟨_, hprod⟩ ⟨t, rfl⟩
      rw [List.prod_append] at hprod
      exact hdvd ⟨t.prod, hprod.symm⟩
    rw [hset, Set.ncard_empty]

-- For `2 ≤ c < m`, the ordered factorizations of `m` into factors at least `2` that do not begin
-- with `c` and have `c` as a part of MacMahon's partition are the factorizations `u ++ v` with `u`
-- a factorization of `c` other than `[c]` and `v` a factorization of `m / c`: there are
-- `(f(c) - 1) f(m / c)` of them when `c` divides `m`, and none otherwise (part (ia) of the proof of
-- Munagi's Theorem 3).
theorem ncard_factorizations_inter_mem (c m : ℕ) (hc : 2 ≤ c) (hcm : c < m) :
    ({as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m} ∩
        {as | as.head? ≠ some c ∧ c ∈ perfectPartitionOfFactorization as}).ncard =
      if c ∣ m then (orderedFactorizationCount c - 1) * orderedFactorizationCount (m / c)
      else 0 := by
  classical
  split_ifs with hdvd
  · set Sc : Set (List ℕ) := {u | (∀ a ∈ u, 2 ≤ a) ∧ u.prod = c} with hSc
    set Sm : Set (List ℕ) := {v | (∀ a ∈ v, 2 ≤ a) ∧ v.prod = m / c} with hSm
    have hmc : 2 ≤ m / c := by
      obtain ⟨k, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ (by omega)]
      rcases k with _ | _ | k
      · simp at hcm
      · simp at hcm
      · omega
    have hset : {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m} ∩
        {as | as.head? ≠ some c ∧ c ∈ perfectPartitionOfFactorization as} =
        (fun q : List ℕ × List ℕ => q.1 ++ q.2) '' ((Sc \ {[c]}) ×ˢ Sm) := by
      ext as
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod,
        Set.mem_sdiff, Set.mem_singleton_iff, Prod.exists, hSc, hSm]
      constructor
      · rintro ⟨⟨has, hprod⟩, hhead, hmem⟩
        obtain ⟨u, v, rfl, hv, hu⟩ := (mem_perfectPartitionOfFactorization_iff has hc).mp hmem
        have hu2 : ∀ a ∈ u, 2 ≤ a := fun a ha => has a (List.mem_append_left v ha)
        have hv2 : ∀ a ∈ v, 2 ≤ a := fun a ha => has a (List.mem_append_right u ha)
        refine ⟨u, v, ⟨⟨⟨hu2, hu⟩, ?_⟩, hv2, ?_⟩, rfl⟩
        · rintro rfl
          exact hhead (by simp)
        · rw [List.prod_append, hu] at hprod
          rw [← hprod, Nat.mul_div_cancel_left _ (by omega)]
      · rintro ⟨u, v, ⟨⟨⟨hu2, hu⟩, hune⟩, hv2, hv⟩, rfl⟩
        have hall : ∀ a ∈ u ++ v, 2 ≤ a := fun a ha => by
          rcases List.mem_append.mp ha with ha | ha
          · exact hu2 a ha
          · exact hv2 a ha
        have hvne : v ≠ [] := by
          rintro rfl
          simp only [List.prod_nil] at hv
          omega
        refine ⟨⟨hall, ?_⟩, ?_, (mem_perfectPartitionOfFactorization_iff hall hc).mpr
          ⟨u, v, rfl, hvne, hu⟩⟩
        · rw [List.prod_append, hu, hv, Nat.mul_div_cancel' hdvd]
        · cases u with
          | nil =>
            simp only [List.prod_nil] at hu
            omega
          | cons a u' =>
            simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
            rintro rfl
            apply hune
            have hu' : u'.prod = 1 := by
              rw [List.prod_cons] at hu
              have : a * u'.prod = a * 1 := by rw [hu, mul_one]
              exact Nat.eq_of_mul_eq_mul_left (by omega) this
            rw [eq_nil_of_prod_eq_one (fun x hx => hu2 x (List.mem_cons_of_mem a hx)) hu']
    have hinj : Set.InjOn (fun q : List ℕ × List ℕ => q.1 ++ q.2) ((Sc \ {[c]}) ×ˢ Sm) := by
      rintro ⟨u, v⟩ ⟨⟨⟨hu2, hu⟩, -⟩, hv2, -⟩ ⟨u', v'⟩ ⟨⟨⟨-, hu'⟩, -⟩, -, -⟩ h
      have hall : ∀ a ∈ u ++ v, 2 ≤ a := fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        · exact hu2 a ha
        · exact hv2 a ha
      obtain ⟨rfl, rfl⟩ := append_inj_of_prod_eq hall h (hu.trans hu'.symm)
      rfl
    have hmem : [c] ∈ Sc := ⟨by simpa using hc, by simp⟩
    rw [hset, hinj.ncard_image, Set.ncard_prod, Set.ncard_sdiff_singleton_of_mem hmem,
      hSc, hSm, (finite_and_ncard_factorizations c).2, (finite_and_ncard_factorizations _).2]
  · have hset : {as : List ℕ | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = m} ∩
        {as | as.head? ≠ some c ∧ c ∈ perfectPartitionOfFactorization as} = ∅ := by
      ext as
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro ⟨has, hprod⟩ _ hmem
      obtain ⟨u, v, rfl, _, hu⟩ := (mem_perfectPartitionOfFactorization_iff has hc).mp hmem
      rw [List.prod_append, hu] at hprod
      exact hdvd ⟨v.prod, hprod.symm⟩
    rw [hset, Set.ncard_empty]


-- No part of MacMahon's partition of a factorization that begins with `2(r + 1)` equals `r + 1`.
private theorem succ_notMem_perfectPartitionOfFactorization_two_mul {r : ℕ} (hr : 1 ≤ r)
    (t : List ℕ) : r + 1 ∉ perfectPartitionOfFactorization (2 * (r + 1) :: t) := by
  rw [perfectPartitionOfFactorization.eq_2]
  intro hmem
  rcases Multiset.mem_add.mp hmem with h | h
  · have := Multiset.eq_of_mem_replicate h
    omega
  · obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp h
    rcases y with _ | y
    · omega
    · have e : 2 * (r + 1) * (y + 1) = 2 * (r + 1) * y + 2 * (r + 1) := by ring
      omega

-- The factorizations `(r + 1) · 2 · t` and `2(r + 1) · t` give the same Type-A partition: `r + 1`
-- parts `1` added to the first, a part `r + 1` added to the second (part (i) of the proof of
-- Munagi's Theorem 3).
private theorem perfectPartitionOfFactorization_succ_two_add (r : ℕ) (t : List ℕ) :
    perfectPartitionOfFactorization ((r + 1) :: 2 :: t) + Multiset.replicate (r + 1) 1 =
      perfectPartitionOfFactorization (2 * (r + 1) :: t) + {r + 1} := by
  rw [perfectPartitionOfFactorization.eq_2, perfectPartitionOfFactorization.eq_2,
    perfectPartitionOfFactorization.eq_2, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_map]
  have hmap : (perfectPartitionOfFactorization t).map ((fun x => (r + 1) * x) ∘ fun x => 2 * x) =
      (perfectPartitionOfFactorization t).map (fun x => 2 * (r + 1) * x) :=
    Multiset.map_congr rfl fun x _ => by simp only [Function.comp_apply]; ring
  have hrep : Multiset.replicate (2 * (r + 1) - 1) (1 : ℕ) =
      Multiset.replicate (r + 1 - 1) 1 + Multiset.replicate (r + 1) 1 := by
    rw [← Multiset.replicate_add]
    congr 1
    omega
  have h2 : (2 : ℕ) - 1 = 1 := rfl
  rw [hmap, hrep, h2, Multiset.replicate_one, mul_one]
  abel

-- If adding `r + 1` parts `1` to MacMahon's partition of a factorization that begins with `r + 1`,
-- and adding a part `r + 1` to that of a nonempty factorization that does not, give the same
-- partition, then the first factorization begins with `r + 1, 2`: these are the only duplicates
-- (part (i) of the proof of Munagi's Theorem 3).
private theorem exists_eq_succ_two_of_add_eq {r : ℕ} (hr : 1 ≤ r) {t bs : List ℕ}
    (ht : ∀ a ∈ t, 2 ≤ a) (hbs : ∀ b ∈ bs, 2 ≤ b) (hb : bs.head? ≠ some (r + 1)) (hbne : bs ≠ [])
    (h : perfectPartitionOfFactorization ((r + 1) :: t) + Multiset.replicate (r + 1) 1 =
      perfectPartitionOfFactorization bs + {r + 1}) :
    ∃ t', t = 2 :: t' := by
  obtain ⟨b, u, rfl⟩ := List.exists_cons_of_ne_nil hbne
  have hb2 : 2 ≤ b := hbs b (by simp)
  have h1 := congrArg (Multiset.count 1) h
  have hs1 : ({r + 1} : Multiset ℕ).count 1 = 0 :=
    Multiset.count_eq_zero_of_notMem fun hm => by
      have := Multiset.mem_singleton.mp hm
      omega
  rw [Multiset.count_add, Multiset.count_add,
    count_one_perfectPartitionOfFactorization (r + 1) (by omega) t,
    count_one_perfectPartitionOfFactorization b hb2 u, Multiset.count_replicate_self,
    hs1] at h1
  obtain rfl : b = 2 * (r + 1) := by omega
  have hrep : ∀ n, (Multiset.replicate n (1 : ℕ)).count (r + 1) = 0 := fun n =>
    Multiset.count_eq_zero_of_notMem fun hm => by
      have := Multiset.eq_of_mem_replicate hm
      omega
  have hinj : Function.Injective (fun x : ℕ => (r + 1) * x) := fun x y hxy =>
    Nat.eq_of_mul_eq_mul_left (by omega) hxy
  have hm1 : ((perfectPartitionOfFactorization t).map (fun x => (r + 1) * x)).count (r + 1) =
      (perfectPartitionOfFactorization t).count 1 := by
    have := Multiset.count_map_eq_count' (fun x => (r + 1) * x) (perfectPartitionOfFactorization t)
      hinj 1
    simpa only [mul_one] using this
  have hm2 : ((perfectPartitionOfFactorization u).map (fun x => 2 * (r + 1) * x)).count (r + 1) =
      0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro hm
    obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hm
    rcases y with _ | y
    · omega
    · have e : 2 * (r + 1) * (y + 1) = 2 * (r + 1) * y + 2 * (r + 1) := by ring
      omega
  have h2 := congrArg (Multiset.count (r + 1)) h
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_singleton_self, hrep (r + 1),
    perfectPartitionOfFactorization.eq_2, perfectPartitionOfFactorization.eq_2,
    Multiset.count_add, Multiset.count_add, hrep, hrep, hm1, hm2] at h2
  cases t with
  | nil => simp [perfectPartitionOfFactorization] at h2
  | cons c t' =>
    have hc := ht c (by simp)
    rw [count_one_perfectPartitionOfFactorization c hc t'] at h2
    obtain rfl : c = 2 := by omega
    exact ⟨t', rfl⟩

-- `2(r + 1)` divides `N - r` exactly when `N ≡ r (mod 2(r + 1))`.
private theorem two_mul_succ_dvd_sub_iff {r N : ℕ} (hN : r ≤ N) :
    2 * (r + 1) ∣ N - r ↔ N % (2 * (r + 1)) = r := by
  constructor
  · rintro ⟨k, hk⟩
    have hN' : N = r + 2 * (r + 1) * k := by omega
    rw [hN', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · intro h
    refine ⟨N / (2 * (r + 1)), ?_⟩
    have := Nat.div_add_mod N (2 * (r + 1))
    omega

-- `r + 1` divides `N - r` exactly when `N ≡ r` or `N ≡ -1 (mod 2(r + 1))`.
private theorem succ_dvd_sub_iff {r N : ℕ} (hN : r ≤ N) :
    r + 1 ∣ N - r ↔ N % (2 * (r + 1)) = r ∨ N % (2 * (r + 1)) = 2 * (r + 1) - 1 := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · left
      have e : (r + 1) * (2 * j) = 2 * (r + 1) * j := by ring
      exact (two_mul_succ_dvd_sub_iff hN).mp ⟨j, by omega⟩
    · right
      have e : (r + 1) * (2 * j + 1) = 2 * (r + 1) * j + (r + 1) := by ring
      have hN' : N = 2 * r + 1 + 2 * (r + 1) * j := by omega
      rw [hN', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro (h | h)
    · exact (Nat.dvd_mul_left (r + 1) 2).trans ((two_mul_succ_dvd_sub_iff hN).mpr h)
    · refine ⟨2 * (N / (2 * (r + 1))) + 1, ?_⟩
      have := Nat.div_add_mod N (2 * (r + 1))
      have e : (r + 1) * (2 * (N / (2 * (r + 1))) + 1) =
          2 * (r + 1) * (N / (2 * (r + 1))) + (r + 1) := by ring
      omega

/-- **Number of Type-A double-perfect partitions.** Let $f(n)$ be the number of ordered
factorizations of $n$ into factors greater than $1$. Let $r \ge 1$ and $N \ge 2(r+1)$, that is,
$1 \le r \le \lfloor (N-2)/2 \rfloor$, and put $M = 2(r+1)$. The number $d_r(N)$ of Type-A
double-perfect partitions of $N$ of order $r$ is
$f(N-r) - f((N-r)/M) - (f(r+1) - 1) f((N-r)/(r+1))$ if $N \equiv r \pmod M$,
$f(N-r) - (f(r+1) - 1) f((N-r)/(r+1))$ if $N \equiv -1 \pmod M$, and $f(N-r)$ otherwise.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 3, display (18) (`integers-2025-A109-thm-3`). -/
theorem typeADoublePerfect_ncard (r N : ℕ) (hr : 1 ≤ r) (hN : 2 * (r + 1) ≤ N) :
    ({l | IsTypeADoublePerfect r N l}.ncard : ℤ) =
      if N % (2 * (r + 1)) = r then
        (orderedFactorizationCount (N - r) : ℤ) -
          orderedFactorizationCount ((N - r) / (2 * (r + 1))) -
          ((orderedFactorizationCount (r + 1) : ℤ) - 1) *
            orderedFactorizationCount ((N - r) / (r + 1))
      else if N % (2 * (r + 1)) = 2 * (r + 1) - 1 then
        (orderedFactorizationCount (N - r) : ℤ) -
          ((orderedFactorizationCount (r + 1) : ℤ) - 1) *
            orderedFactorizationCount ((N - r) / (r + 1))
      else orderedFactorizationCount (N - r) := by
  classical
  let S : Set (List ℕ) := {as | (∀ a ∈ as, 2 ≤ a) ∧ as.prod = N - r}
  let B₁ : Set (List ℕ) :=
    {as | as.head? ≠ some (r + 1) ∧ r + 1 ∈ perfectPartitionOfFactorization as}
  let B₂ : Set (List ℕ) := {as | ∃ t, as = [r + 1, 2] ++ t}
  let Φ : List ℕ → Multiset ℕ := fun as =>
    if as.head? = some (r + 1) then
      perfectPartitionOfFactorization as + Multiset.replicate (r + 1) 1
    else perfectPartitionOfFactorization as + {r + 1}
  have hne : ∀ as : List ℕ, as.prod = N - r → as ≠ [] := by
    rintro as h rfl
    simp only [List.prod_nil] at h
    omega
  have hD : {l | IsTypeADoublePerfect r N l} = Φ '' (S \ (B₁ ∪ B₂)) := by
    ext l
    constructor
    · intro hl
      obtain ⟨β, hβ, hcase⟩ := (isTypeADoublePerfect_iff r N hr hN l).mp hl
      obtain ⟨as, has, hprod, rfl⟩ := exists_factorization_of_perfect _ _ hβ
      have hprod' : as.prod = N - r := by omega
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hne _ hprod')
      have ha : 2 ≤ a := has a (by simp)
      have ht : ∀ x ∈ t, 2 ≤ x := fun x hx => has x (by simp [hx])
      have hc := count_one_perfectPartitionOfFactorization a ha t
      rcases hcase with ⟨hc1, rfl⟩ | ⟨hc1, hnot, rfl⟩
      · obtain rfl : a = r + 1 := by omega
        by_cases ht2 : ∃ t', t = 2 :: t'
        · obtain ⟨t', rfl⟩ := ht2
          refine ⟨2 * (r + 1) :: t', ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact ht x (by simp [hx])
          · simp only [List.prod_cons] at hprod' ⊢
            rw [← hprod']
            ring
          · rintro (⟨-, hmem⟩ | ⟨w, hw⟩)
            · exact succ_notMem_perfectPartitionOfFactorization_two_mul hr t' hmem
            · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
              omega
          · have h2r : 2 * (r + 1) ≠ r + 1 := by omega
            simp only [Φ, List.head?_cons, Option.some.injEq, h2r, ↓reduceIte]
            exact (perfectPartitionOfFactorization_succ_two_add r t').symm
        · refine ⟨(r + 1) :: t, ⟨⟨has, hprod'⟩, ?_⟩, ?_⟩
          · rintro (⟨hh, -⟩ | ⟨w, hw⟩)
            · exact hh rfl
            · apply ht2
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
              exact ⟨w, hw.2⟩
          · simp [Φ]
      · have har : a ≠ r + 1 := by omega
        refine ⟨a :: t, ⟨⟨has, hprod'⟩, ?_⟩, ?_⟩
        · rintro (⟨-, hmem⟩ | ⟨w, hw⟩)
          · exact hnot hmem
          · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
            exact har hw.1
        · simp [Φ, har]
    · rintro ⟨as, ⟨⟨has, hprod⟩, hbad⟩, rfl⟩
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hne _ hprod)
      have ha : 2 ≤ a := has a (by simp)
      have hβ := isPerfectPartition_perfectPartitionOfFactorization (a :: t) has
      rw [hprod] at hβ
      have hc := count_one_perfectPartitionOfFactorization a ha t
      refine (isTypeADoublePerfect_iff r N hr hN _).mpr ⟨_, hβ, ?_⟩
      by_cases har : a = r + 1
      · subst har
        left
        exact ⟨by omega, by simp [Φ]⟩
      · right
        refine ⟨by omega, fun hmem => hbad (Or.inl ⟨by simpa using har, hmem⟩), by simp [Φ, har]⟩
  have hinj : Set.InjOn Φ (S \ (B₁ ∪ B₂)) := by
    rintro as ⟨⟨has, hprod⟩, hbad⟩ bs ⟨⟨hbs, hprodb⟩, hbadb⟩ h
    by_cases ha : as.head? = some (r + 1) <;> by_cases hb : bs.head? = some (r + 1) <;>
      simp only [Φ, ha, hb, ↓reduceIte] at h
    · exact perfectPartitionOfFactorization_inj has hbs (add_right_cancel h)
    · exfalso
      apply hbad
      right
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hne _ hprod)
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      obtain ⟨t', rfl⟩ := exists_eq_succ_two_of_add_eq (t := t) hr
        (fun x hx => has x (List.mem_cons_of_mem _ hx)) hbs hb (hne _ hprodb) h
      exact ⟨t', rfl⟩
    · exfalso
      apply hbadb
      right
      obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil (hne _ hprodb)
      simp only [List.head?_cons, Option.some.injEq] at hb
      subst hb
      obtain ⟨t', rfl⟩ := exists_eq_succ_two_of_add_eq (t := t) hr
        (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) has ha (hne _ hprod) h.symm
      exact ⟨t', rfl⟩
    · exact perfectPartitionOfFactorization_inj has hbs (add_right_cancel h)
  have hfin : S.Finite := (finite_and_ncard_factorizations (N - r)).1
  have hS : S.ncard = orderedFactorizationCount (N - r) :=
    (finite_and_ncard_factorizations (N - r)).2
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard S (B₁ ∪ B₂) hfin
  have hdisj : Disjoint (S ∩ B₁) (S ∩ B₂) := by
    rw [Set.disjoint_left]
    rintro as ⟨-, hh, -⟩ ⟨-, t, rfl⟩
    exact hh rfl
  have h2 : (S ∩ (B₁ ∪ B₂)).ncard = (S ∩ B₁).ncard + (S ∩ B₂).ncard := by
    rw [Set.inter_union_distrib_left]
    exact Set.ncard_union_eq hdisj (hfin.subset Set.inter_subset_left)
      (hfin.subset Set.inter_subset_left)
  have hB₁ : (S ∩ B₁).ncard = if r + 1 ∣ N - r then
      (orderedFactorizationCount (r + 1) - 1) * orderedFactorizationCount ((N - r) / (r + 1))
      else 0 :=
    ncard_factorizations_inter_mem (r + 1) (N - r) (by omega) (by omega)
  have hB₂ : (S ∩ B₂).ncard = if 2 * (r + 1) ∣ N - r then
      orderedFactorizationCount ((N - r) / (2 * (r + 1))) else 0 := by
    have h := ncard_factorizations_prefix [r + 1, 2] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega) (N - r)
    have hp : ([r + 1, 2] : List ℕ).prod = 2 * (r + 1) := by
      simp only [List.prod_cons, List.prod_nil]
      ring
    rw [hp] at h
    exact h
  have hf1 : 1 ≤ orderedFactorizationCount (r + 1) := by
    rw [← (finite_and_ncard_factorizations (r + 1)).2]
    refine (Set.ncard_pos (finite_and_ncard_factorizations (r + 1)).1).mpr ⟨[r + 1], ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      omega
    · simp
  rw [hD, hinj.ncard_image]
  rw [h2, hB₁, hB₂, hS] at h1
  have hM := two_mul_succ_dvd_sub_iff (r := r) (N := N) (by omega)
  have hC := succ_dvd_sub_iff (r := r) (N := N) (by omega)
  split_ifs with hr₁ hr₂
  · have hd1 : r + 1 ∣ N - r := hC.mpr (Or.inl hr₁)
    have hd2 : 2 * (r + 1) ∣ N - r := hM.mpr hr₁
    simp only [hd1, hd2, ↓reduceIte] at h1
    zify [hf1] at h1
    linarith
  · have hnM : ¬ 2 * (r + 1) ∣ N - r := fun h => hr₁ (hM.mp h)
    have hd1 : r + 1 ∣ N - r := hC.mpr (Or.inr hr₂)
    simp only [hd1, hnM, ↓reduceIte] at h1
    zify [hf1] at h1
    linarith
  · have hnC : ¬ r + 1 ∣ N - r := fun h => (hC.mp h).elim hr₁ hr₂
    have hnM : ¬ 2 * (r + 1) ∣ N - r := fun h => hr₁ (hM.mp h)
    simp only [hnC, hnM, ↓reduceIte] at h1
    zify at h1
    linarith

end

end MetaMathlibExt
