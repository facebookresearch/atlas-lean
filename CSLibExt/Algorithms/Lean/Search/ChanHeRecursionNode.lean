/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Search.ConvolutionThreeSum
public import CSLibExt.Algorithms.Lean.Search.ThreeSumHashingModulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One node of the Chan-He recursion

Chan and He reduce 3SUM on three finite sets of integers to Convolution-3SUM by hashing with
`x ↦ x mod M`. At a node of their recursion, with sets `P`, `Q`, `R` and a modulus `M ≥ 1`, an
element of one of the sets is light if no other element of that set is congruent to it modulo
`M` (`lightElements`), and heavy otherwise (`heavyElements`). This file proves that the node has a
solution whose three elements are light if and only if one Convolution-3SUM instance of length
`2M` has a solution, and that a solution that uses a heavy element is a solution of the child node
in which that element's set is replaced by its heavy elements.

For an integer `K ≥ 1` with `3 |a| < K` for every element `a` of the three sets, the instance is
made of the arrays `chanHeSummandArray P M K`, `chanHeSummandArray Q M K` and
`chanHeTargetArray R M K`. The first two hold each light element `s` of their set at the index
`s mod M`, and `K` at every other index; the third holds `-r`, for each light element `r` of `R`,
at the two indices `(-r) mod M` and `(-r) mod M + M`, and `4K` at every other index. Light elements
of one set lie in distinct residue classes (`eq_of_mem_lightElements_of_modEq`), so each index
holds at most one of them.

A solution `p + q + r = 0` with `p`, `q`, `r` light gives the indices `i = p mod M` and
`j = q mod M`: then `i + j < 2M` and `i + j ≡ -r (mod M)`, so `i + j` is `(-r) mod M` or
`(-r) mod M + M`. Conversely, every entry other than `K` and `4K` has absolute value below `K / 3`,
so a sum of two entries that involves `K`, or that should equal `4K`, matches no target.

## Main definitions

* `threeSumSolutions`: the solutions of 3SUM on three sets.
* `lightElements`: the light elements of a finite set of integers for a modulus.
* `chanHeSummandArray`, `chanHeTargetArray`: the arrays of the Convolution-3SUM instance of a node.

## Main statements

* `chanHe_recursion_node`: one node of the recursion is correct.

## References

* Timothy M. Chan and Qizheng He, *Reducing 3SUM to Convolution-3SUM*, Symposium on Simplicity in
  Algorithms (SOSA), SIAM, 2020, pp. 1–7, <https://doi.org/10.1137/1.9781611976014.1>
  ([open copy](https://people.csail.mit.edu/virgi/6.s078/papers/sosa3sum.pdf)): Definition 2.1
  and the overview of Pătraşcu's reduction (p. 2), Lemmas 2.3 and 2.4 and Section 3 (p. 3), and
  Section 4, "A simple randomized recursive algorithm" (p. 4).
-/

open Finset

namespace Cslib.Algorithms.Lean.ThreeSum

@[expose] public section

/-- **Solutions of 3SUM on three sets.** For finite sets $P$, $Q$, $R$ of integers, the solutions
of the instance $(P, Q, R)$ are the triples $(p, q, r) \in P \times Q \times R$ with
$p + q + r = 0$.

Source: T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in
Algorithms (SOSA), 2020, Definition 2.1 (p. 2), which asks whether such a triple exists, for three
sets of $n$ integers each. -/
def threeSumSolutions (P Q R : Finset ℤ) : Finset (ℤ × ℤ × ℤ) :=
  {x ∈ P ×ˢ Q ×ˢ R | x.1 + x.2.1 + x.2.2 = 0}

/-- **Light elements.** For a finite set $S$ of integers and a natural number $M$, the light
elements of $S$ for $M$ are the elements of $S$ that are not heavy for $M$ (`heavyElements`): the
elements $s \in S$ such that no element $t \in S$ with $t \ne s$ satisfies $t \equiv s \pmod{M}$.
For the hash function $x \mapsto x \bmod M$ they are the elements that Chan and He call good for
the threshold $t = 0$, those whose bucket holds no other element.

Source: T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in
Algorithms (SOSA), 2020, Lemma 2.4 and Section 3, Case II (p. 3). -/
def lightElements (S : Finset ℤ) (M : ℕ) : Finset ℤ :=
  S \ heavyElements S M

end

public section

variable {S : Finset ℤ} {M : ℕ}

theorem mem_threeSumSolutions {P Q R : Finset ℤ} {p q r : ℤ} :
    (p, q, r) ∈ threeSumSolutions P Q R ↔ p ∈ P ∧ q ∈ Q ∧ r ∈ R ∧ p + q + r = 0 := by
  simp [threeSumSolutions, and_assoc]

theorem mem_lightElements {s : ℤ} :
    s ∈ lightElements S M ↔ s ∈ S ∧ ∀ t ∈ S, t ≡ s [ZMOD M] → t = s := by
  rw [lightElements, mem_sdiff, mem_heavyElements]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun t ht hts => by_contra fun hne => h ⟨hs, t, ht, hne, hts⟩⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun ⟨_, t, ht, hne, hts⟩ => hne (h t ht hts)⟩

theorem lightElements_subset : lightElements S M ⊆ S :=
  sdiff_subset

-- Light elements of one set lie in distinct residue classes.
theorem eq_of_mem_lightElements_of_modEq {s t : ℤ} (hs : s ∈ lightElements S M)
    (ht : t ∈ lightElements S M) (h : t ≡ s [ZMOD M]) : t = s :=
  (mem_lightElements.1 hs).2 t (lightElements_subset ht) h

-- So a residue class modulo `M` holds at most one light element.
theorem existsUnique_mem_lightElements_emod_eq {c : ℤ}
    (h : ∃ s ∈ lightElements S M, s % M = c) : ∃! s, s ∈ lightElements S M ∧ s % M = c := by
  obtain ⟨s, hs, hsc⟩ := h
  exact ⟨s, ⟨hs, hsc⟩, fun t ⟨ht, htc⟩ =>
    eq_of_mem_lightElements_of_modEq hs ht (htc.trans hsc.symm)⟩

-- An index `k` equal to `(-r) mod M` or to `(-r) mod M + M` is congruent to `-r` modulo `M`.
private theorem modEq_neg_of_eq_emod_or {r k : ℤ} (h : k = (-r) % M ∨ k = (-r) % M + M) :
    k ≡ -r [ZMOD M] := by
  rcases h with rfl | rfl
  · exact Int.mod_modEq _ _
  · change ((-r) % M + M) % M = (-r) % M
    rw [Int.add_emod_right, Int.emod_emod]

-- So such an index is reached from at most one light element.
theorem existsUnique_mem_lightElements_index {k : ℤ}
    (h : ∃ r ∈ lightElements S M, k = (-r) % M ∨ k = (-r) % M + M) :
    ∃! r, r ∈ lightElements S M ∧ (k = (-r) % M ∨ k = (-r) % M + M) := by
  obtain ⟨r, hr, hk⟩ := h
  refine ⟨r, ⟨hr, hk⟩, fun t ⟨ht, htk⟩ => eq_of_mem_lightElements_of_modEq hr ht ?_⟩
  exact Int.neg_modEq_neg.1
    ((modEq_neg_of_eq_emod_or htk).symm.trans (modEq_neg_of_eq_emod_or hk))

end

@[expose] public section

/-- **Summand array of a Chan-He node.** For a finite set $S$ of integers, a natural number $M$
and an integer $K$, this is the integer array of length $2M$, indexed by $0, \dots, 2M - 1$, whose
entry at $i$ is the light element $s$ of $S$ for $M$ (`lightElements`) with $s \bmod M = i$ when
there is one, and $K$ otherwise. For $M \ge 1$, $s \bmod M$ is the remainder of $s$ on division by
$M$, in $\{0, \dots, M - 1\}$; for $M = 0$ the array is empty.

Source: T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in
Algorithms (SOSA), 2020, p. 2, where the overview of Pătraşcu's reduction places each element $x$
of the first two sets at the location $h(x)$ of its array, and p. 3, where each instance picks out
at most a single element from each bucket. -/
def chanHeSummandArray (S : Finset ℤ) (M : ℕ) (K : ℤ) (i : Fin (2 * M)) : ℤ :=
  if h : ∃ s ∈ lightElements S M, s % M = ((i : ℕ) : ℤ) then
    (lightElements S M).choose (fun s => s % M = ((i : ℕ) : ℤ))
      (existsUnique_mem_lightElements_emod_eq h)
  else K

/-- **Target array of a Chan-He node.** For a finite set $R$ of integers, a natural number $M$ and
an integer $K$, this is the integer array of length $2M$, indexed by $0, \dots, 2M - 1$, whose
entry at $k$ is $-r$ for the light element $r$ of $R$ for $M$ (`lightElements`) with
$k = (-r) \bmod M$ or $k = (-r) \bmod M + M$ when there is one, and $4K$ otherwise. For $M \ge 1$,
$(-r) \bmod M$ is the remainder of $-r$ on division by $M$, in $\{0, \dots, M - 1\}$; for $M = 0$
the array is empty.

Source: T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in
Algorithms (SOSA), 2020, p. 2, where the overview of Pătraşcu's reduction places the negation of
each element $x$ of the third set at the location $h(-x)$ of its array, and the proof of Lemma 2.3
(p. 3), by which $h(x) + h(y)$ is $h(x + y)$ or $h(x + y) + p$ for the hash function
$h(x) = x \bmod p$. -/
def chanHeTargetArray (R : Finset ℤ) (M : ℕ) (K : ℤ) (k : Fin (2 * M)) : ℤ :=
  if h : ∃ r ∈ lightElements R M, ((k : ℕ) : ℤ) = (-r) % M ∨ ((k : ℕ) : ℤ) = (-r) % M + M then
    -(lightElements R M).choose
      (fun r => ((k : ℕ) : ℤ) = (-r) % M ∨ ((k : ℕ) : ℤ) = (-r) % M + M)
      (existsUnique_mem_lightElements_index h)
  else 4 * K

end

public section

variable {S : Finset ℤ} {M : ℕ} {K : ℤ}

theorem chanHeSummandArray_eq_of_mem {s : ℤ} {i : Fin (2 * M)} (hs : s ∈ lightElements S M)
    (hi : s % M = ((i : ℕ) : ℤ)) : chanHeSummandArray S M K i = s := by
  rw [chanHeSummandArray, dite_eq_left ⟨s, hs, hi⟩, choose_eq_iff]
  exact ⟨hs, hi⟩

theorem chanHeSummandArray_eq_of_forall_ne {i : Fin (2 * M)}
    (h : ∀ s ∈ lightElements S M, s % M ≠ ((i : ℕ) : ℤ)) : chanHeSummandArray S M K i = K := by
  rw [chanHeSummandArray, dite_eq_right]
  rintro ⟨s, hs, hi⟩
  exact h s hs hi

-- Each entry of a summand array is a light element of its set, or `K`.
theorem chanHeSummandArray_cases (S : Finset ℤ) (M : ℕ) (K : ℤ) (i : Fin (2 * M)) :
    (∃ s ∈ lightElements S M, chanHeSummandArray S M K i = s) ∨
      chanHeSummandArray S M K i = K := by
  by_cases h : ∃ s ∈ lightElements S M, s % M = ((i : ℕ) : ℤ)
  · obtain ⟨s, hs, hi⟩ := h
    exact Or.inl ⟨s, hs, chanHeSummandArray_eq_of_mem hs hi⟩
  · exact Or.inr (chanHeSummandArray_eq_of_forall_ne fun s hs hi => h ⟨s, hs, hi⟩)

theorem chanHeTargetArray_eq_of_mem {r : ℤ} {k : Fin (2 * M)} (hr : r ∈ lightElements S M)
    (hk : ((k : ℕ) : ℤ) = (-r) % M ∨ ((k : ℕ) : ℤ) = (-r) % M + M) :
    chanHeTargetArray S M K k = -r := by
  rw [chanHeTargetArray, dite_eq_left ⟨r, hr, hk⟩, neg_inj, choose_eq_iff]
  exact ⟨hr, hk⟩

theorem chanHeTargetArray_eq_of_forall_not {k : Fin (2 * M)}
    (h : ∀ r ∈ lightElements S M, ¬ (((k : ℕ) : ℤ) = (-r) % M ∨ ((k : ℕ) : ℤ) = (-r) % M + M)) :
    chanHeTargetArray S M K k = 4 * K := by
  rw [chanHeTargetArray, dite_eq_right]
  rintro ⟨r, hr, hk⟩
  exact h r hr hk

-- Each entry of a target array is the negation of a light element of its set, or `4K`.
theorem chanHeTargetArray_cases (S : Finset ℤ) (M : ℕ) (K : ℤ) (k : Fin (2 * M)) :
    (∃ r ∈ lightElements S M, chanHeTargetArray S M K k = -r) ∨
      chanHeTargetArray S M K k = 4 * K := by
  by_cases h : ∃ r ∈ lightElements S M, ((k : ℕ) : ℤ) = (-r) % M ∨ ((k : ℕ) : ℤ) = (-r) % M + M
  · obtain ⟨r, hr, hk⟩ := h
    exact Or.inl ⟨r, hr, chanHeTargetArray_eq_of_mem hr hk⟩
  · exact Or.inr (chanHeTargetArray_eq_of_forall_not fun r hr hk => h ⟨r, hr, hk⟩)

-- `ConvolutionThreeSum` as an existential statement, read off the exhaustive search.
private theorem convolutionThreeSum_iff_exists {n : ℕ} (X Y Z : Fin n → ℤ) :
    ConvolutionThreeSum X Y Z ↔
      ∃ (i j : Fin n) (h : i.val + j.val < n), X i + Y j = Z ⟨i.val + j.val, h⟩ := by
  rw [convolutionThreeSum_iff_any]
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, hij⟩
    by_cases h : i.val + j.val < n
    · exact ⟨i, j, h, of_decide_eq_true (by simpa only [dite_eq_left h] using hij)⟩
    · simp only [dite_eq_right h, Bool.false_eq_true] at hij
  · rintro ⟨i, j, h, heq⟩
    exact ⟨i, j, by simp [h, heq]⟩

-- The light solutions of a node are those of its Convolution-3SUM instance.
theorem exists_light_solution_iff_convolutionThreeSum (P Q R : Finset ℤ) {M : ℕ} (hM : 1 ≤ M)
    {K : ℤ} (hK : 1 ≤ K) (hKa : ∀ a ∈ P ∪ Q ∪ R, 3 * |a| < K) :
    (∃ p q r, (p, q, r) ∈ threeSumSolutions P Q R ∧ p ∈ lightElements P M ∧
        q ∈ lightElements Q M ∧ r ∈ lightElements R M) ↔
      ConvolutionThreeSum (chanHeSummandArray P M K) (chanHeSummandArray Q M K)
        (chanHeTargetArray R M K) := by
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  -- Every light element lies strictly between `-K / 3` and `K / 3`.
  have hbound : ∀ S ⊆ P ∪ Q ∪ R, ∀ a ∈ lightElements S M, -K < 3 * a ∧ 3 * a < K :=
    fun S hS a ha => by
      have h := hKa a (hS (lightElements_subset ha))
      have h₁ := le_abs_self a
      have h₂ := neg_abs_le a
      constructor <;> linarith
  rw [convolutionThreeSum_iff_exists]
  constructor
  · rintro ⟨p, q, r, hsol, hp, hq, hr⟩
    have hsum := (mem_threeSumSolutions.1 hsol).2.2.2
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg p hM0.ne')
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg q hM0.ne')
    have haM : (a : ℤ) < M := ha ▸ Int.emod_lt_of_pos p hM0
    have hbM : (b : ℤ) < M := hb ▸ Int.emod_lt_of_pos q hM0
    have hab : a + b < 2 * M := by omega
    -- The index `a + b` lies in `[0, 2M)` and is congruent to `p + q = -r` modulo `M`, so it is
    -- `(-r) mod M` or `(-r) mod M + M`.
    have hmod : ((a + b : ℕ) : ℤ) % M = (-r) % M := by
      have h : ((a + b : ℕ) : ℤ) ≡ p + q [ZMOD M] := by
        push_cast
        rw [← ha, ← hb]
        exact (Int.mod_modEq p M).add (Int.mod_modEq q M)
      rw [show p + q = -r by omega] at h
      exact h
    have hk : ((a + b : ℕ) : ℤ) = (-r) % M ∨ ((a + b : ℕ) : ℤ) = (-r) % M + M := by
      rcases lt_or_ge ((a + b : ℕ) : ℤ) M with hlt | hge
      · left
        rw [← hmod, Int.emod_eq_of_lt (by omega) hlt]
      · right
        have h₁ : (((a + b : ℕ) : ℤ) - M) % M = ((a + b : ℕ) : ℤ) - M :=
          Int.emod_eq_of_lt (by omega) (by omega)
        have h₂ := Int.add_emod_right (((a + b : ℕ) : ℤ) - M) M
        rw [sub_add_cancel, h₁] at h₂
        rw [← hmod, h₂]
        ring
    refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, hab, ?_⟩
    change chanHeSummandArray P M K ⟨a, _⟩ + chanHeSummandArray Q M K ⟨b, _⟩ =
      chanHeTargetArray R M K ⟨a + b, hab⟩
    rw [chanHeSummandArray_eq_of_mem (i := ⟨a, by omega⟩) hp ha,
      chanHeSummandArray_eq_of_mem (i := ⟨b, by omega⟩) hq hb,
      chanHeTargetArray_eq_of_mem (k := ⟨a + b, hab⟩) hr hk]
    omega
  · rintro ⟨i, j, hij, heq⟩
    -- Each entry is `K` or `4K`, or lies strictly between `-K / 3` and `K / 3`; so a sum that
    -- involves `K`, or that should equal `4K`, matches no entry.
    have hX : (-K < 3 * chanHeSummandArray P M K i ∧ 3 * chanHeSummandArray P M K i < K) ∨
        chanHeSummandArray P M K i = K := by
      rcases chanHeSummandArray_cases P M K i with ⟨p, hp, h⟩ | h
      · exact Or.inl (h ▸ hbound P (subset_union_left.trans subset_union_left) p hp)
      · exact Or.inr h
    have hY : (-K < 3 * chanHeSummandArray Q M K j ∧ 3 * chanHeSummandArray Q M K j < K) ∨
        chanHeSummandArray Q M K j = K := by
      rcases chanHeSummandArray_cases Q M K j with ⟨q, hq, h⟩ | h
      · exact Or.inl (h ▸ hbound Q (subset_union_right.trans subset_union_left) q hq)
      · exact Or.inr h
    have hZ : (-K < 3 * chanHeTargetArray R M K ⟨i + j, hij⟩ ∧
          3 * chanHeTargetArray R M K ⟨i + j, hij⟩ < K) ∨
        chanHeTargetArray R M K ⟨i + j, hij⟩ = 4 * K := by
      rcases chanHeTargetArray_cases R M K ⟨i + j, hij⟩ with ⟨r, hr, h⟩ | h
      · have := hbound R subset_union_right r hr
        exact Or.inl (by rw [h]; omega)
      · exact Or.inr h
    obtain ⟨p, hp, hXi⟩ := (chanHeSummandArray_cases P M K i).resolve_right (by omega)
    obtain ⟨q, hq, hYj⟩ := (chanHeSummandArray_cases Q M K j).resolve_right (by omega)
    obtain ⟨r, hr, hZk⟩ := (chanHeTargetArray_cases R M K ⟨i + j, hij⟩).resolve_right (by omega)
    exact ⟨p, q, r, mem_threeSumSolutions.2 ⟨lightElements_subset hp, lightElements_subset hq,
      lightElements_subset hr, by omega⟩, hp, hq, hr⟩

/-- **One node of the Chan-He recursion.** Let $P$, $Q$, $R$ be finite sets of integers and
$M \ge 1$ a natural number. Call an element of one of the sets light for $M$ if no other element
of that set is congruent to it modulo $M$ (`lightElements`), and heavy otherwise
(`heavyElements`). Let $K \ge 1$ be an integer with $3 |a| < K$ for every
$a \in P \cup Q \cup R$, and let $X$, $Y$, $Z$ be the integer arrays of length $2M$ given by
`chanHeSummandArray P M K`, `chanHeSummandArray Q M K` and `chanHeTargetArray R M K`: $X[i] = p$
when $p$ is the light element of $P$ with $p \bmod M = i$, $Y[j] = q$ likewise for $Q$, and
$Z[\rho] = Z[\rho + M] = -r$ when $r$ is the light element of $R$ with $(-r) \bmod M = \rho$;
every other entry of $X$ and $Y$ is $K$, and every other entry of $Z$ is $4K$. Then:

1. $(P, Q, R)$ has a solution, a triple $(p, q, r) \in P \times Q \times R$ with $p + q + r = 0$
   (`threeSumSolutions`), whose three elements are light if and only if the Convolution-3SUM
   instance $(X, Y, Z)$ with $N = 2M$ has a solution: indices $i, j$ with $i + j < 2M$ and
   $X[i] + Y[j] = Z[i + j]$ (`ConvolutionThreeSum`);
2. every solution of $(P, Q, R)$ whose element of $P$ is heavy is a solution of the child
   instance in which $P$ is replaced by its set of heavy elements, and likewise for $Q$ and
   for $R$.

Light elements of one set lie in distinct residue classes modulo $M$, so each entry is well
defined.

Source: T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in
Algorithms (SOSA), 2020, Section 4, "A simple randomized recursive algorithm" (p. 4): Case I
recurses on the instance in which a set is replaced by its bad elements, and Case II reduces the
solutions with three good elements to instances of Convolution-3SUM, as in Section 3 (p. 3). The
statement takes the hash function $x \mapsto x \bmod M$, as Sections 3 and 5 do, and the threshold
$t = 0$ of Lemma 2.4 (p. 3); the source does not spell out the arrays. -/
theorem chanHe_recursion_node (P Q R : Finset ℤ) {M : ℕ} (hM : 1 ≤ M) {K : ℤ} (hK : 1 ≤ K)
    (hKa : ∀ a ∈ P ∪ Q ∪ R, 3 * |a| < K) :
    ((∃ p q r, (p, q, r) ∈ threeSumSolutions P Q R ∧ p ∈ lightElements P M ∧
          q ∈ lightElements Q M ∧ r ∈ lightElements R M) ↔
        ConvolutionThreeSum (chanHeSummandArray P M K) (chanHeSummandArray Q M K)
          (chanHeTargetArray R M K)) ∧
      (∀ p q r, (p, q, r) ∈ threeSumSolutions P Q R → p ∈ heavyElements P M →
        (p, q, r) ∈ threeSumSolutions (heavyElements P M) Q R) ∧
      (∀ p q r, (p, q, r) ∈ threeSumSolutions P Q R → q ∈ heavyElements Q M →
        (p, q, r) ∈ threeSumSolutions P (heavyElements Q M) R) ∧
      (∀ p q r, (p, q, r) ∈ threeSumSolutions P Q R → r ∈ heavyElements R M →
        (p, q, r) ∈ threeSumSolutions P Q (heavyElements R M)) := by
  refine ⟨exists_light_solution_iff_convolutionThreeSum P Q R hM hK hKa, ?_, ?_, ?_⟩
  · intro p q r hsol hp
    obtain ⟨-, hq, hr, hsum⟩ := mem_threeSumSolutions.1 hsol
    exact mem_threeSumSolutions.2 ⟨hp, hq, hr, hsum⟩
  · intro p q r hsol hq
    obtain ⟨hp, -, hr, hsum⟩ := mem_threeSumSolutions.1 hsol
    exact mem_threeSumSolutions.2 ⟨hp, hq, hr, hsum⟩
  · intro p q r hsol hr
    obtain ⟨hp, hq, -, hsum⟩ := mem_threeSumSolutions.1 hsol
    exact mem_threeSumSolutions.2 ⟨hp, hq, hr, hsum⟩

end

end Cslib.Algorithms.Lean.ThreeSum
