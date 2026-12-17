/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.Natarajan
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # Natarajan's lemma: the binomial-sum bound

Over a finite label type `β` with `k` elements, a finite set of labelings of `n` points whose
Natarajan dimension is at most `d` has at most `∑_{i ≤ d} C(n, i) C(k, 2) ^ i` elements, and so
does the set of labelings that a concept class of Natarajan dimension at most `d` realizes on
`n` sample points.

## Main statements

- `card_le_sum_choose_of_nDimLE`: the bound for a finite set of labelings of `n` points.
- `natarajan_lemma_sum`: the bound for the labelings a concept class realizes on `n` sample
  points, with its polynomial and binary refinements.

## Implementation notes

The proof inducts on `n` by splitting off the first point. A labeling of the other points that
extends with `s` labels at the first point is counted once among the tails and
`C(s, 2) ≥ s - 1` times among the unordered pairs of labels. The tails that extend with both
labels of a fixed pair have Natarajan dimension at most `d - 1`, since adding the first point
to a set they N-shatter gives a set that the labelings N-shatter. Pascal's rule for the sum
closes the induction. A concept class is reduced to its labelings of the sample points; a set
of sample indices that these labelings N-shatter has distinct sample points, so its image is a
set of the same size that the class N-shatters.
-/

public section

namespace Cslib.MachineLearning.PACLearning

open Finset

section Labelings

variable {β : Type*}

/-- The bound at `n = 0` is `1`. -/
private theorem sum_choose_zero_mul_pow (K d : ℕ) :
    ∑ i ∈ range (d + 1), (0 : ℕ).choose i * K ^ i = 1 := by
  rw [sum_range_succ']
  simp

/-- Pascal's rule for the bound. -/
private theorem sum_choose_succ_mul_pow (n K d : ℕ) :
    ∑ i ∈ range (d + 2), (n + 1).choose i * K ^ i =
      ∑ i ∈ range (d + 2), n.choose i * K ^ i + K * ∑ i ∈ range (d + 1), n.choose i * K ^ i := by
  rw [sum_range_succ' (fun i => (n + 1).choose i * K ^ i),
    sum_range_succ' (fun i => n.choose i * K ^ i)]
  simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib, Nat.choose_zero_right, mul_sum]
  have h : ∀ i, n.choose i * K ^ (i + 1) = K * (n.choose i * K ^ i) := fun i => by ring
  simp only [h]
  ring

/-- A label set of size `m` has at least `m - 1` unordered pairs. -/
private theorem le_one_add_choose_two (m : ℕ) : m ≤ 1 + m.choose 2 := by
  rcases m with _ | m
  · simp
  · rw [Nat.choose_succ_succ', Nat.choose_one_right]
    omega

/-- The sum of the first `d + 1` binomial coefficients `C(n, i)` is at most `(n + 1) ^ d`. -/
private theorem sum_range_choose_le_succ_pow (n d : ℕ) :
    ∑ i ∈ range (d + 1), n.choose i ≤ (n + 1) ^ d := by
  rw [add_pow]
  refine sum_le_sum fun i hi => ?_
  simp only [one_pow, mul_one, Nat.cast_id]
  calc n.choose i ≤ n ^ i := Nat.choose_le_pow n i
    _ ≤ n ^ i * d.choose i :=
      Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hi)))

/-- If the tails of a set of labelings N-shatter `T`, the labelings N-shatter the shifted set. -/
private theorem nShatters_map_succ_of_tail {n : ℕ} {R : ConceptClass (Fin (n + 1)) β}
    {R' : ConceptClass (Fin n) β} (hR' : ∀ t ∈ R', ∃ r ∈ R, Fin.tail r = t) {T : Finset (Fin n)}
    (h : NShatters R' T) : NShatters R (T.map (Fin.succEmb n)) := by
  classical
  obtain ⟨f₀, f₁, hne, hwit⟩ := h
  obtain ⟨t₀, ht₀, -, -⟩ := hwit ∅ (empty_subset T)
  obtain ⟨r₀, -, -⟩ := hR' t₀ ht₀
  refine ⟨Fin.cons (r₀ 0) f₀, Fin.cons (r₀ 0) f₁, ?_, fun U hU => ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    simpa using hne j hj
  · obtain ⟨t, ht, ht1, ht0⟩ := hwit (T.filter fun j => j.succ ∈ U) (filter_subset _ _)
    obtain ⟨r, hr, rfl⟩ := hR' t ht
    refine ⟨r, hr, fun i hi => ?_, fun i hi hiU => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp (hU hi)
      simpa [Fin.tail] using ht1 j (mem_filter.mpr ⟨hj, hi⟩)
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      simpa [Fin.tail] using ht0 j hj fun hjU => hiU (mem_filter.mp hjU).2

/-- If the tails that extend with both labels `a ≠ b` N-shatter `T`, the labelings N-shatter `T`
shifted together with the first point. -/
private theorem nShatters_insert_zero {n : ℕ} {R : ConceptClass (Fin (n + 1)) β} {a b : β}
    (hab : a ≠ b) {R' : ConceptClass (Fin n) β}
    (hR' : ∀ t ∈ R', Fin.cons a t ∈ R ∧ Fin.cons b t ∈ R) {T : Finset (Fin n)}
    (h : NShatters R' T) : NShatters R (insert 0 (T.map (Fin.succEmb n))) := by
  classical
  obtain ⟨f₀, f₁, hne, hwit⟩ := h
  refine ⟨Fin.cons a f₀, Fin.cons b f₁, ?_, fun U hU => ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simpa using hab
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      simpa using hne j hj
  · obtain ⟨t, ht, ht1, ht0⟩ := hwit (T.filter fun j => j.succ ∈ U) (filter_subset _ _)
    have htR := hR' t ht
    refine ⟨if (0 : Fin (n + 1)) ∈ U then Fin.cons b t else Fin.cons a t,
      by split_ifs <;> simp [htR.1, htR.2], fun i hi => ?_, fun i hi hiU => ?_⟩
    · rcases mem_insert.mp (hU hi) with rfl | hi'
      · simp [hi]
      · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi'
        have := ht1 j (mem_filter.mpr ⟨hj, hi⟩)
        split_ifs <;> simpa using this
    · rcases mem_insert.mp hi with rfl | hi'
      · simp [hiU]
      · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi'
        have := ht0 j hj fun hjU => hiU (mem_filter.mp hjU).2
        split_ifs <;> simpa using this

/-- **Binomial-sum bound for labelings of bounded Natarajan dimension.** Let $\beta$ be a
finite label type with $k$ elements, and let $R$ be a finite set of labelings
$\{0, \dots, n - 1\} \to \beta$ of $n$ points whose Natarajan dimension is at most $d$: no set
$S$ of $d + 1$ points is N-shattered by $R$, where $R$ N-shatters $S$ if there are labelings
$f_0$ and $f_1$ with $f_0(i) \ne f_1(i)$ for every $i \in S$ such that every subset
$T \subseteq S$ is realized by some $r \in R$ with $r(i) = f_1(i)$ for $i \in T$ and
$r(i) = f_0(i)$ for $i \in S \setminus T$. Then

$$
|R| \le \sum_{i=0}^{d} \binom{n}{i} \binom{k}{2}^{i}.
$$

The cases $n = 0$, $d = 0$, $k \le 1$ and $R = \emptyset$ are included.

Source: derived here. -/
theorem card_le_sum_choose_of_nDimLE [Fintype β] {n : ℕ} (R : Finset (Fin n → β)) (d : ℕ)
    (hd : NDimLE (↑R : ConceptClass (Fin n) β) d) :
    R.card ≤ ∑ i ∈ range (d + 1), n.choose i * (Fintype.card β).choose 2 ^ i := by
  classical
  induction n generalizing d with
  | zero =>
    rw [sum_choose_zero_mul_pow]
    exact card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
  | succ n ih =>
    rcases d with _ | d
    · have hR : R.card ≤ 1 :=
        card_le_one.mpr fun r hr r' hr' =>
          funext fun i => nDimLE_zero _ hd r r' (mem_coe.mpr hr) (mem_coe.mpr hr') i
      simpa using hR
    · set K := (Fintype.card β).choose 2 with hK
      set L : (Fin n → β) → Finset β := fun t => univ.filter fun a => Fin.cons a t ∈ R with hL
      set tails := R.image Fin.tail with htails
      set pairs := (univ : Finset β).powersetCard 2 with hpairs
      -- Each labeling is its label at the first point together with its tail.
      have h1 : R.card ≤ ∑ t ∈ tails, (L t).card := by
        rw [card_eq_sum_card_fiberwise (f := Fin.tail) (t := tails)
          fun r hr => mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hr))]
        refine sum_le_sum fun t _ => card_le_card_of_injOn (· 0) ?_ ?_
        · intro r hr
          obtain ⟨hrR, hrt⟩ := mem_filter.mp (mem_coe.mp hr)
          refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
          rw [← hrt, Fin.cons_self_tail]
          exact hrR
        · intro r hr r' hr' (h : r 0 = r' 0)
          rw [← Fin.cons_self_tail r, ← Fin.cons_self_tail r', (mem_filter.mp (mem_coe.mp hr)).2,
            (mem_filter.mp (mem_coe.mp hr')).2, h]
      -- A label set of size `s` has at least `s - 1` unordered pairs.
      have h2 : ∀ t, (L t).card ≤ 1 + ((L t).powersetCard 2).card := fun t => by
        rw [card_powersetCard]
        exact le_one_add_choose_two _
      -- Count the pairs of labels of each tail the other way round.
      have h3 : ∑ t ∈ tails, ((L t).powersetCard 2).card =
          ∑ P ∈ pairs, (tails.filter fun t => P ⊆ L t).card := by
        have hpow : ∀ t, (L t).powersetCard 2 = pairs.filter fun P => P ⊆ L t := fun t => by
          ext P
          simp [hpairs, mem_powersetCard, and_comm]
        simp only [hpow]
        exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun t P => P ⊆ L t)
      -- The tails have Natarajan dimension at most `d + 1`.
      have h4 : tails.card ≤ ∑ i ∈ range (d + 2), n.choose i * K ^ i := by
        refine ih tails (d + 1) fun T hT hsh => hd (T.map (Fin.succEmb n)) ?_
          (nShatters_map_succ_of_tail (fun t ht => ?_) hsh)
        · rw [card_map, hT]
        · obtain ⟨r, hr, rfl⟩ := mem_image.mp (mem_coe.mp ht)
          exact ⟨r, mem_coe.mpr hr, rfl⟩
      -- The tails extending with both labels of a pair have Natarajan dimension at most `d`.
      have h5 : ∀ P ∈ pairs, (tails.filter fun t => P ⊆ L t).card ≤
          ∑ i ∈ range (d + 1), n.choose i * K ^ i := by
        intro P hP
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hP).2
        refine ih _ d fun T hT hsh => hd (insert 0 (T.map (Fin.succEmb n))) ?_
          (nShatters_insert_zero hab (fun t ht => ?_) hsh)
        · rw [card_insert_of_notMem (by simp), card_map, hT]
        · have hsub := (mem_filter.mp (mem_coe.mp ht)).2
          exact ⟨mem_coe.mpr (mem_filter.mp (hsub (mem_insert_self a {b}))).2,
            mem_coe.mpr (mem_filter.mp (hsub (mem_insert_of_mem (mem_singleton_self b)))).2⟩
      calc R.card ≤ ∑ t ∈ tails, (L t).card := h1
        _ ≤ ∑ t ∈ tails, (1 + ((L t).powersetCard 2).card) := sum_le_sum fun t _ => h2 t
        _ = tails.card + ∑ P ∈ pairs, (tails.filter fun t => P ⊆ L t).card := by
          rw [sum_add_distrib, h3, sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ range (d + 2), n.choose i * K ^ i +
            ∑ P ∈ pairs, ∑ i ∈ range (d + 1), n.choose i * K ^ i :=
          add_le_add h4 (sum_le_sum h5)
        _ = ∑ i ∈ range (d + 2), (n + 1).choose i * K ^ i := by
          rw [sum_const, hpairs, card_powersetCard, card_univ, smul_eq_mul,
            sum_choose_succ_mul_pow]

/-- Labelings that a class of Natarajan dimension at most `d` realizes on sample points `x`
have Natarajan dimension at most `d` as labelings of the sample indices. -/
private theorem nDimLE_of_eval {α : Type*} {C : ConceptClass α β} {d n : ℕ} (hd : NDimLE C d)
    (x : Fin n → α) (R : Finset (Fin n → β)) (hR : ∀ r ∈ R, ∃ c ∈ C, ∀ i, r i = c (x i)) :
    NDimLE (↑R : ConceptClass (Fin n) β) d := by
  classical
  intro T hT hsh
  obtain ⟨f₀, f₁, hne, hwit⟩ := hsh
  -- The sample points indexed by a shattered set are distinct.
  have hinj : Set.InjOn x ↑T := by
    intro i hi j hj hxij
    by_contra hij
    obtain ⟨r, hr, hr1, hr0⟩ := hwit {i} (singleton_subset_iff.mpr hi)
    obtain ⟨r', hr', -, hr'0⟩ := hwit ∅ (empty_subset _)
    obtain ⟨c, -, hc⟩ := hR r (mem_coe.mp hr)
    obtain ⟨c', -, hc'⟩ := hR r' (mem_coe.mp hr')
    have e1 : f₁ i = f₀ j := by
      rw [← hr1 i (mem_singleton_self i), ← hr0 j hj (by simpa [eq_comm] using hij), hc, hc,
        hxij]
    have e0 : f₀ i = f₀ j := by
      rw [← hr'0 i hi (notMem_empty i), ← hr'0 j hj (notMem_empty j), hc', hc', hxij]
    exact hne i hi (e0.trans e1.symm)
  have hTne : T.Nonempty := card_pos.mp (by omega)
  have : Nonempty (Fin n) := ⟨hTne.choose⟩
  have hg : ∀ i ∈ T, Function.invFunOn x ↑T (x i) = i := fun i hi =>
    hinj.leftInvOn_invFunOn (mem_coe.mpr hi)
  apply hd (T.image x) (by rw [card_image_of_injOn hinj, hT])
  refine ⟨f₀ ∘ Function.invFunOn x ↑T, f₁ ∘ Function.invFunOn x ↑T, ?_, fun U hU => ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    simpa [hg i hi] using hne i hi
  · obtain ⟨r, hr, hr1, hr0⟩ := hwit (T.filter fun i => x i ∈ U) (filter_subset _ _)
    obtain ⟨c, hc, hrc⟩ := hR r (mem_coe.mp hr)
    refine ⟨c, hc, fun y hy => ?_, fun y hy hyU => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp (hU hy)
      rw [← hrc, hr1 i (mem_filter.mpr ⟨hi, hy⟩)]
      simp [hg i hi]
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      rw [← hrc, hr0 i hi fun h => hyU (mem_filter.mp h).2]
      simp [hg i hi]

end Labelings

/-- **Natarajan's lemma.** A concept class of Natarajan dimension at most `d`,
over a finite label type of cardinality `k`, realizes at most
`∑ i ∈ Finset.range (d + 1), n.choose i * (k.choose 2) ^ i` distinct
evaluation vectors on `n` sample points. The domain and class may be infinite,
and sample points may repeat. Taking `α = Fin n` and `x = id` gives the bound
for any set of labelings of `n` points.

For `1 ≤ k`, the sum is at most
`(∑ i ∈ Finset.range (d + 1), n.choose i) * k ^ (2 * d)`,
which is at most `(n + 1) ^ d * k ^ (2 * d)`. For `k = 2`, the sum
is the Sauer–Shelah sum. Empty samples, empty classes and `d = 0` are allowed.

Sources: B. K. Natarajan, "On Learning Sets and Functions",
*Machine Learning* 4 (1989), 67–97; S. Shalev-Shwartz and S. Ben-David,
*Understanding Machine Learning: From Theory to Algorithms*,
Cambridge University Press, 2014, Chapter 29. -/
theorem natarajan_lemma_sum {α β : Type*} [Fintype β]
    (C : ConceptClass α β) (d : ℕ) (hd : NDimLE C d)
    (n : ℕ) (x : Fin n → α) :
    let k := Fintype.card β
    let r := ((fun c : α → β => fun i : Fin n => c (x i)) '' C).ncard
    let B := ∑ i ∈ Finset.range (d + 1), n.choose i * (k.choose 2) ^ i
    let S := ∑ i ∈ Finset.range (d + 1), n.choose i
    r ≤ B ∧
      (1 ≤ k → B ≤ S * k ^ (2 * d) ∧
        S * k ^ (2 * d) ≤ (n + 1) ^ d * k ^ (2 * d)) ∧
      (k = 2 → B = S ∧ r ≤ S) := by
  intro k r B S
  have hr : r ≤ B := by
    classical
    let R : Finset (Fin n → β) :=
      univ.filter fun v => v ∈ (fun c : α → β => fun i : Fin n => c (x i)) '' C
    have hrR : r = R.card := by
      change ((fun c : α → β => fun i : Fin n => c (x i)) '' C).ncard = R.card
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [R]
    rw [hrR]
    refine card_le_sum_choose_of_nDimLE R d (nDimLE_of_eval hd x R fun v hv => ?_)
    obtain ⟨c, hc, rfl⟩ := (mem_filter.mp hv).2
    exact ⟨c, hc, fun i => rfl⟩
  refine ⟨hr, fun hk => ⟨?_, ?_⟩, fun hk => ?_⟩
  · rw [sum_mul]
    refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    calc (k.choose 2) ^ i ≤ (k ^ 2) ^ i := Nat.pow_le_pow_left (Nat.choose_le_pow k 2) i
      _ = k ^ (2 * i) := by rw [← pow_mul]
      _ ≤ k ^ (2 * d) := Nat.pow_le_pow_right hk (by have := mem_range.mp hi; omega)
  · exact Nat.mul_le_mul_right _ (sum_range_choose_le_succ_pow n d)
  · have hB : B = S := by
      simp only [B, S, hk, Nat.choose_self, one_pow, mul_one]
    exact ⟨hB, hB ▸ hr⟩

end Cslib.MachineLearning.PACLearning
