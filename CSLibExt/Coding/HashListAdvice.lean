/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.BoundedUniversalHashing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Combinatorics.Coding.ListDecoding
import Mathlib.Tactic

/-!
# Hash agreement lists and bounded advice

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §20.4.1, proof of Theorem 20.4.3, (20.1), and Algorithm 20.4.4, pp.
401–403. The storage theorem uses list enumeration and an advice index in its proof. Here only
the finite list and recovery mechanism are formalized, with a strict agreement test and an
alphabet-independent cap.
-/

@[expose] public section

namespace Cslib.CodingTheory.HashListAdvice

open Cslib.Crypto.BoundedUniversalHashing Finset Real
open MathlibExt.Combinatorics.Coding.ListDecoding

variable {K X Y S : Type*} [Fintype K] [Fintype X]

/-- **Strict hash agreement list.** Given a finite input space, a finite key space of size $m$,
a hash family $H$, and a deterministic response function $A$, list all inputs whose fraction of
matches with $A(s,\cdot)$ exceeds $\sqrt\varepsilon$ at state $s$. The intended parameters are
$m>0$ and $\varepsilon\ge0$; by convention the quotient at $m=0$ and the real square root of a
negative number are both zero. The output alphabet and state space need not be finite.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §20.4.1, proof of Theorem 20.4.3, (20.1), and Algorithm 20.4.4, pp.
401–403. The book enumerates hash words near a response vector in a closed ball. Here
membership requires strictly more than a √ε fraction of matches; the zero-denominator and
negative-square-root conventions belong to this definition. -/
noncomputable def agreementList (H : K → X → Y) (A : S → K → Y) (ε : ℝ) (s : S) : Finset X := by
  classical
  exact univ.filter fun x ↦ √ε < ((univ.filter fun k ↦ A s k = H k x).card : ℝ) / Fintype.card K

/-- **Advice-indexed decoder.** Given a finite input type and $m$ keys, fix a hash family $H$,
a deterministic response function $A$, a real parameter $\varepsilon$ and a state $s$. Enumerate
all inputs with agreement fraction strictly greater than $\sqrt\varepsilon$ by a fixed bijection
with a finite ordinal. An index among $m^2$ possibilities selects the corresponding input, or
returns `none` if out of range. The quotient for $m=0$ and square root for $\varepsilon<0$ are
zero by convention. Neither the target input nor an efficiency assumption is used.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §20.4.1, proof of Theorem 20.4.3, (20.1), and Algorithm 20.4.4, pp.
401–403. The book selects a list entry using advice in its decompression argument. Here a fixed
finite enumeration, strict agreement and an index below m² define a partial decoder, returning
none for an out-of-range entry. -/
noncomputable def adviceDecode (H : K → X → Y) (A : S → K → Y) (ε : ℝ) (s : S)
    (a : Fin (Fintype.card K ^ 2)) : Option X :=
  let L := agreementList H A ε s
  if h : a.val < L.card then some (L.equivFin.symm ⟨a.val, h⟩).val else none

private theorem reindex_count {m : ℕ} (e : Fin m ≃ K) (f g : K → Y) [DecidableEq Y] :
    m - hammingDist (f ∘ e) (g ∘ e) = (univ.filter fun k ↦ f k = g k).card := by
  rw [← card_filter_eq]
  exact card_equiv e (fun _ ↦ by simp)

/-- **Uniform ambiguity bound.** Suppose $H$ on a finite input type is $\varepsilon$-bounded
universal: the finite key space is nonempty, $\varepsilon\ge0$, and distinct inputs collide on
at most that fraction of the keys. At any state the number of inputs agreeing with its fixed
responses on strictly more than a $\sqrt\varepsilon$ fraction is at most $m^2$, where $m$ is
the number of keys. There is no alphabet-size factor and no required margin above the cutoff.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §20.4.1, proof of Theorem 20.4.3, (20.1), and Algorithm 20.4.4, pp.
401–403. The proof quotes a Johnson list bound of qm² for its q-ary code. Here strict agreement
above √ε yields the sharper count m² without an alphabet factor; this bound is proved here. -/
theorem card_agreementList_le {H : K → X → Y} {ε : ℝ} (hH : IsBoundedUniversal H ε)
    (A : S → K → Y) (s : S) : (agreementList H A ε s).card ≤ Fintype.card K ^ 2 := by
  classical
  let m := Fintype.card K
  let e : Fin m ≃ K := (Fintype.equivFin K).symm
  let word (x : X) : Fin m → Y := (fun k ↦ H k x) ∘ e
  let y : Fin m → Y := A s ∘ e
  let L := agreementList H A ε s
  let a := ⌊√ε * m⌋₊ + 1
  let b := ⌊ε * m⌋₊
  have hm : (0 : ℝ) < m := by exact_mod_cast Fintype.card_pos_iff.mpr hH.1
  have hε := hH.2.1
  have hr := sqrt_nonneg ε
  have enough (x : X) (hx : x ∈ L) : a ≤ m - hammingDist y (word x) := by
    rw [reindex_count e (A s) (fun k ↦ H k x)]
    exact (Nat.floor_lt (mul_nonneg hr hm.le)).2 ((lt_div_iff₀ hm).mp (mem_filter.mp hx).2)
  rcases L.eq_empty_or_nonempty with hL | ⟨z, hz⟩
  · change L.card ≤ _
    simp [hL]
  have ha : a ≤ m := (enough z hz).trans (Nat.sub_le ..)
  have hgap : m * b < a ^ 2 := by
    have hs : √ε * m < (a : ℝ) := by simpa [a] using Nat.lt_floor_add_one (√ε * m)
    have hs' := (sq_lt_sq₀ (mul_nonneg hr hm.le) (Nat.cast_nonneg a)).2 hs
    have hb : (b : ℝ) ≤ ε * m := Nat.floor_le (mul_nonneg hε hm.le)
    rw [mul_pow, sq_sqrt hε] at hs'
    exact_mod_cast (show (m : ℝ) * b < (a : ℝ) ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left hb hm.le])
  have hbm : b < m := by
    by_contra! hle
    have h₁ := Nat.mul_le_mul_left m hle
    have h₂ := Nat.pow_le_pow_left ha 2
    nlinarith
  have sep (x x' : X) (hne : x ≠ x') : m - b ≤ hammingDist (word x) (word x') := by
    have hc := hH.2.2 x x' hne
    rw [collisionProbability] at hc
    have hc' := Nat.le_floor ((div_le_iff₀ hm).mp hc)
    rw [← reindex_count e (fun k ↦ H k x) (fun k ↦ H k x')] at hc'
    change m - hammingDist (word x) (word x') ≤ b at hc'
    omega
  have inj : Function.Injective word := by
    intro x x' heq
    by_contra hx
    have h := sep x x' hx
    rw [heq, hammingDist_self] at h
    omega
  have bound := card_le_mul_of_johnson (L.image word) y (d := m - b) (e := m - a)
    (Nat.sub_le ..) (Nat.sub_le ..) (by
      rintro _ hx _ hx' hne
      obtain ⟨x, _, rfl⟩ := mem_image.mp hx
      obtain ⟨x', _, rfl⟩ := mem_image.mp hx'
      exact sep x x' (fun h ↦ hne (congrArg word h))) (by
      intro w hw
      obtain ⟨x, hxL, heq⟩ := mem_image.mp hw
      rw [← heq]
      have h := enough x hxL
      have hd : hammingDist y (word x) ≤ m := by
        simpa using (hammingDist_le_card_fintype (x := y) (y := word x))
      omega) (by simpa [Nat.sub_sub_self hbm.le, Nat.sub_sub_self ha] using hgap)
  rw [card_image_of_injective _ inj] at bound
  exact bound.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))

open scoped Classical in
/-- **Recovery with finite advice.** Fix a finite input set, a nonempty set of $m$ keys, and a
hash family such that the outputs of distinct inputs agree on at most an $\varepsilon$
fraction of keys, where $\varepsilon\ge0$. Fix a deterministic response for each state and
key. For a state $s$ and input $x$, suppose the fraction of responses matching its hashes
exceeds $\sqrt\varepsilon$. The same decoder, given $s$ and a suitable natural index below
$m^2$, returns $x$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §20.4.1, proof of Theorem 20.4.3, (20.1), and Algorithm 20.4.4, pp.
401–403. The proof of the storage theorem selects the correct message by its list index. Here
for a deterministic response state and strict agreement above √ε, some index below m² suffices;
the conclusion is finite recovery, not a description-length lower bound. -/
theorem exists_advice_of_agreement {H : K → X → Y} {ε : ℝ} (hH : IsBoundedUniversal H ε)
    (A : S → K → Y) (s : S) (x : X)
    (hx : √ε < ((univ.filter fun k ↦ A s k = H k x).card : ℝ) / Fintype.card K) :
    ∃ a : Fin (Fintype.card K ^ 2), adviceDecode H A ε s a = some x := by
  classical
  let L := agreementList H A ε s
  have hx' : x ∈ L := mem_filter.mpr ⟨mem_univ _, hx⟩
  let j := L.equivFin ⟨x, hx'⟩
  refine ⟨j.castLE (card_agreementList_le hH A s), ?_⟩
  simp [adviceDecode, L, j, Fin.castLE, j.isLt]

end Cslib.CodingTheory.HashListAdvice
