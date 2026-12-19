/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Product fingerprints for equality of multisets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. The textbook supplies polynomial identity testing
and its root-count bound, not the multiset comparison algorithm or its refined error analysis for
shared factors.
-/

open Polynomial Finset Fintype

namespace MathlibExt.MultisetProductTests

variable {F : Type*} [Field F]

/-- **Bag polynomial.** Over a field, use one linear factor $X-a$ for every occurrence of
$a$ in the multiset. In particular the empty bag gives the constant polynomial one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3, p. 13, starts with a polynomial. This monic root encoding supplies the
polynomial for the multiset comparison. -/
@[expose] public noncomputable def poly (A : Multiset F) : F[X] := (A.map fun a ↦ X - C a).prod

/-- **One-pass fingerprint at a fixed field point.** For a finite multiset $A$ and seed $z$,
multiply the scalar differences $z-a$. The product does not require an ordering of the bag.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3, p. 13, evaluates a polynomial. This particular product accumulates its value
directly from the arriving symbols. -/
@[expose] public def fingerprint (z : F) (A : Multiset F) : F := (A.map (z - ·)).prod

/-- **Evaluation, insertion and merge.** With a single field seed $z$, the empty state is
one, inserting $a$ multiplies the state by $z-a$, and adding bags multiplies their states.
The result equals evaluation of the formal bag polynomial, including when $z$ is an item.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3, p. 13, calls for polynomial evaluation. The merge and update identities for
streaming multisets are established here. -/
public theorem stream (z a : F) (A B : Multiset F) : fingerprint z 0 = 1 ∧
    fingerprint z (a ::ₘ A) = (z - a) * fingerprint z A ∧
    fingerprint z (A + B) = fingerprint z A * fingerprint z B ∧
    (poly A).eval z = fingerprint z A := by
  simp [fingerprint, poly, eval_multiset_prod, Multiset.map_map]

/-- **List-stream implementation.** Starting with any previous field state $u$, fold over
the incoming items in list order, multiplying by $z-a$ at each step. The final state is
$u$ times the multiset fingerprint, so permutations of the stream cannot change it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3, p. 13, uses an evaluation oracle. This left-to-right scalar update
implements the oracle for the bag polynomial considered here. -/
public theorem fold_stream (z u : F) (items : List F) :
    items.foldl (fun v a ↦ v * (z - a)) u = u * fingerprint z (items : Multiset F) := by
  induction items generalizing u with
  | nil => simp [fingerprint]
  | cons a l ih => simp [List.foldl_cons, ih, fingerprint, mul_assoc]

/-- **Repeated field roots still identify the bag.** Over any field the multiset of roots
of the formal polynomial recovers all input multiplicities. Thus unequal bags give a nonzero
formal difference, even if it evaluates to zero at every point of a small finite field.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, pp. 13–14, tests a formal polynomial difference. The injective bag encoding here uses
multiplicities, without differentiating in the base field. -/
public theorem faithful (A B : Multiset F) : (poly A).roots = A ∧
    ((poly A - poly B ≠ 0) ↔ A ≠ B) := by
  have h (S : Multiset F) : (poly S).roots = S := roots_multiset_prod_X_sub_C S
  exact ⟨h A, ⟨fun hd e ↦ hd (e ▸ sub_self _), fun he hd ↦ he (by
    simpa only [h] using congrArg Polynomial.roots (sub_eq_zero.mp hd))⟩⟩

private theorem deg (A : Multiset F) : (poly A).natDegree = A.card :=
  natDegree_multiset_prod_X_sub_C_eq_card A

private theorem mon (A : Multiset F) : (poly A).Monic := monic_multisetProd_X_sub_C A

/-- **Residual degree bound and its leading coefficient test.** For residual bags $L,R$,
unequal lengths give degree exactly the larger length. Equal positive lengths $d$ cancel
the monic leading terms, giving degree at most $d-1$; the coefficient at $d-1$ is the
field sum of $R$ minus the field sum of $L$. Unequal sums therefore attain the improved bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, uses the degree of a nonzero polynomial. The bag-specific degree loss and
its sharpness criterion are derived here. -/
public theorem residual_degree (L R : Multiset F) :
    let P := poly L - poly R
    (L.card ≠ R.card → P.natDegree = max L.card R.card) ∧
    (L.card = R.card → P.natDegree ≤ L.card - 1) ∧
    (L.card = R.card → 0 < L.card → P.coeff (L.card - 1) = R.sum - L.sum ∧
      (L.sum ≠ R.sum → P.natDegree = L.card - 1)) := by
  intro P
  have cap : P.natDegree ≤ max L.card R.card := by
    simpa only [deg] using natDegree_sub_le (poly L) (poly R)
  have hcap (e : L.card = R.card) : P.natDegree ≤ L.card - 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr; intro n hn
    by_cases lt : L.card < n
    · exact coeff_eq_zero_of_natDegree_lt (cap.trans_lt (by simpa [← e] using lt))
    · have hN : n = L.card := by omega
      subst n; rw [show P = poly L - poly R from rfl, coeff_sub]
      rw [← deg L, coeff_natDegree, (mon L).leadingCoeff, deg L, e, ← deg R,
        coeff_natDegree, (mon R).leadingCoeff, sub_self]
  refine ⟨fun h ↦ ?_, hcap, fun e hp ↦ ?_⟩
  · rcases lt_or_gt_of_ne h with hl | hl
    · have ht : (poly L).natDegree < (poly R).natDegree := by simpa only [deg] using hl
      rw [max_eq_right hl.le]; exact (natDegree_sub_eq_right_of_natDegree_lt ht).trans (deg R)
    · have ht : (poly R).natDegree < (poly L).natDegree := by simpa only [deg] using hl
      rw [max_eq_left hl.le]; exact (natDegree_sub_eq_left_of_natDegree_lt ht).trans (deg L)
  · have hc : P.coeff (L.card - 1) = R.sum - L.sum := by
      change (poly L - poly R).coeff _ = _; rw [coeff_sub]
      rw [show (poly L).coeff (L.card - 1) = -L.sum from multiset_prod_X_sub_C_coeff_card_pred L hp,
        e, show (poly R).coeff (R.card - 1) = -R.sum from
          multiset_prod_X_sub_C_coeff_card_pred R (e ▸ hp)]; ring
    refine ⟨hc, fun he ↦ natDegree_eq_of_le_of_coeff_ne_zero (hcap e) ?_⟩
    rw [hc]; exact sub_ne_zero.mpr he.symm

variable [DecidableEq F]

/-- **Agreement seeds.** For field-valued bags $A,B$ and a finite sampling alphabet $S$
in the field, keep precisely the seeds returning equal scalar products. If the bags agree,
all seeds pass, so the test has no false rejection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3, p. 13, accepts on zero. The set here records acceptance of the evaluated
difference of the two multiset polynomials. -/
@[expose] public def agreements (S : Finset F) (A B : Multiset F) :=
  S.filter fun z ↦ fingerprint z A = fingerprint z B

/-- **Exact agreement set after removing common multiplicity.**
Over a field, write $H=A∩B$ as a multiset, $L=A-H$, $R=B-H$. For unequal bags, a seed agrees
precisely when it is a symbol of $H$ or a root of the nonzero residual difference. Only roots
outside the common symbol set belong to the second, disjoint part of the displayed decomposition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, bounds zero sets. This finer equality and separation by common
multiplicities are proved for the bag encoding here. -/
public theorem cancel (S : Finset F) {A B : Multiset F} (hAB : A ≠ B) :
    let H := A ∩ B
    let P := poly (A - H) - poly (B - H)
    P ≠ 0 ∧ agreements S A B = (S ∩ H.toFinset) ∪ ((S \ H.toFinset) ∩ P.roots.toFinset) := by
  intro H P
  have hL : A - H + H = A := Multiset.sub_add_cancel Multiset.inter_le_left
  have hR : B - H + H = B := Multiset.sub_add_cancel Multiset.inter_le_right
  have hP : P ≠ 0 := (faithful ..).2.mpr fun h ↦ hAB (hL.symm.trans ((congrArg (· + H) h).trans hR))
  refine ⟨hP, ?_⟩
  ext z
  have hz : fingerprint z H = 0 ↔ z ∈ H := by
    rw [← (stream z z H H).2.2.2, ← IsRoot.def, ← mem_roots (mon H).ne_zero, (faithful H H).1]
  have he : fingerprint z (A - H) = fingerprint z (B - H) ↔ z ∈ P.roots := by
    rw [mem_roots hP, IsRoot.def, show P = _ from rfl, eval_sub, sub_eq_zero]
    rw [(stream z z (A - H) H).2.2.2, (stream z z (B - H) H).2.2.2]
  have hA := (stream z z (A - H) H).2.2.1; rw [hL] at hA
  have hB := (stream z z (B - H) H).2.2.1; rw [hR] at hB
  simp only [agreements, mem_filter, hA, hB, mul_eq_mul_right_iff, he, hz, mem_union,
    mem_inter, mem_sdiff, Multiset.mem_toFinset]; tauto

/-- **False-agreement count.**
Over a field, for unequal bags and any finite seed alphabet $S$, common symbols in $S$ cost one
possible collision each, regardless of their multiplicity. The remaining contribution is bounded
by the longer residual length, less one for equal lengths; the bound is capped by the number of
sampled seeds outside the common symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, gives the univariate root bound. It is applied here only after removing
shared factors and accounting for their distinct zeros. -/
public theorem count (S : Finset F) {A B : Multiset F} (hAB : A ≠ B) :
    let H := A ∩ B
    let L := A - H
    let R := B - H
    let P := poly L - poly R
    let D := if L.card = R.card then L.card - 1 else max L.card R.card
    (agreements S A B).card = (S ∩ H.toFinset).card + ((S \ H.toFinset) ∩ P.roots.toFinset).card ∧
    (agreements S A B).card ≤ (S ∩ H.toFinset).card + min (S \ H.toFinset).card D := by
  intro H L R P D
  have h := (cancel S hAB).2
  have dis : Disjoint (S ∩ H.toFinset) ((S \ H.toFinset) ∩ P.roots.toFinset) := by
    rw [disjoint_left]; intro a ha hb
    exact (mem_sdiff.mp (mem_inter.mp hb).1).2 (mem_inter.mp ha).2
  change agreements S A B = _ ∪ ((S \ H.toFinset) ∩ P.roots.toFinset) at h
  rw [h, card_union_of_disjoint dis]
  refine ⟨rfl, Nat.add_le_add_left (le_min (card_le_card inter_subset_left) ?_) _⟩
  have hdeg : P.natDegree ≤ D := by dsimp [D]; split_ifs with e
                                    · exact (residual_degree L R).2.1 e
                                    · exact ((residual_degree L R).1 e).le
  exact (card_le_card inter_subset_right).trans
    (P.roots.toFinset_card_le.trans (P.card_roots'.trans hdeg))

/-- **Amplification with independent seeds and with sampling without replacement.** For
bags $A,B$, let $b$ be the number of agreeing seeds in a finite nonempty $S$. Among the
$|S|^r$ ordered independent draws exactly $b^r$ pass every comparison. Alternatively, among
all equally likely $r$-subsets for $r≤|S|$, exactly $\binom br$ pass. The latter error is
zero once $r>b$, even if one draw can collide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14, analyze a single random evaluation. These two
finite sampling laws for multiset tests are counted here. -/
public theorem repeat_laws (S : Finset F) (hS : S.Nonempty) (A B : Multiset F) (r : ℕ) :
    let b := (agreements S A B).card
    let T := piFinset (fun _ : Fin r ↦ S)
    let I := T.filter fun z ↦ ∀ i, fingerprint (z i) A = fingerprint (z i) B
    let U := S.powersetCard r
    let J := U.filter fun X ↦ ∀ z ∈ X, fingerprint z A = fingerprint z B
    I.card = b ^ r ∧ (I.card : ℚ) / T.card = ((b : ℚ) / S.card) ^ r ∧
    J.card = b.choose r ∧ (J.card : ℚ) / U.card = (b.choose r : ℚ) / S.card.choose r ∧
    0 < T.card ∧ (0 < U.card ↔ r ≤ S.card) := by
  intro b T I U J
  have hi : I = piFinset fun _ : Fin r ↦ agreements S A B := by
    ext z; simp [I, T, agreements, mem_piFinset, forall_and]
  have hj : J = (agreements S A B).powersetCard r := by
    ext X; simp only [J, U, mem_filter, mem_powersetCard, agreements, subset_iff]
    constructor
    · rintro ⟨⟨sub, size⟩, eqn⟩; exact ⟨fun a ha ↦ ⟨sub ha, eqn a ha⟩, size⟩
    · rintro ⟨sub, size⟩; exact ⟨⟨fun a ha ↦ (sub ha).1, size⟩,
        fun a ha ↦ (sub ha).2⟩
  have hT : T.card = S.card ^ r := by simp [T, card_piFinset]
  have hI : I.card = b ^ r := by rw [hi, card_piFinset]; simp [b]
  rw [hj, card_powersetCard, show U.card = S.card.choose r from card_powersetCard .., hT, hI]
  refine ⟨rfl, by simp [div_pow], rfl, rfl, pow_pos (card_pos.mpr hS) _, ?_⟩
  exact ⟨fun hp ↦ le_of_not_gt (fun hn ↦ hp.ne' (Nat.choose_eq_zero_of_lt hn)), Nat.choose_pos⟩

/-- **Common-symbol multiplicity does not amplify its collision contribution.**
Over a field, for any residual bags $L,R$, inserting any positive number of copies of $a$ into
both augments their agreement seeds only by the possible point $a$ in the sampling set $S$. If
$a$ already was an agreement, the agreement set is unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Lemma 2.4, p. 14, bounds roots by degree. The exact effect of an arbitrarily repeated
shared symbol is checked here rather than charged by its degree. -/
public theorem shared (S : Finset F) (L R : Multiset F) (a : F) (m : ℕ) :
    let H := Multiset.replicate (m + 1) a
    agreements S (L + H) (R + H) = (S ∩ {a}) ∪ agreements S L R := by
  intro H; ext z
  have eh : fingerprint z H = (z - a) ^ (m + 1) := by simp [fingerprint, H, pow_succ']
  simp only [agreements, mem_filter, (stream z z L H).2.2.1, (stream z z R H).2.2.1, eh,
    mul_eq_mul_right_iff, pow_eq_zero_iff (Nat.succ_ne_zero m),
    sub_eq_zero, mem_inter, mem_union, mem_singleton]; tauto

/-- **A deletion-safe product state.** At a fixed field seed $z$, store the number of
occurrences of $z$ and multiply the nonzero factors $z-a$ for all other occurrences. This
retains information that the single product loses when one or more zero factors are present.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3, p. 13, calls for evaluation. This auxiliary state supports valid removals
and is not part of the source algorithm. -/
@[expose] public def state (z : F) (A : Multiset F) : ℕ × F :=
  (A.count z, (A.map fun a ↦ if z = a then 1 else z - a).prod)

/-- **Decoding, merging and removing an existing item.** Counting zero factors separately
recovers the ordinary product and permits deletion without division by zero. Merging two
bags adds the counters and multiplies the field components. Removing a copy of the seed
decrements the counter only; any other removal divides by its nonzero factor.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3, p. 13, evaluates a polynomial; these exact update rules for a changing
multiset, including at a root, are proved here. -/
public theorem updates (z : F) (A B : Multiset F) :
    let s := state z A
    fingerprint z A = (if s.1 = 0 then s.2 else 0) ∧
    state z (A + B) = (s.1 + (state z B).1, s.2 * (state z B).2) ∧
    ∀ a ∈ A, state z (A.erase a) = if z = a then (s.1 - 1, s.2) else (s.1, s.2 / (z - a)) := by
  intro s
  refine ⟨?_, by simp [s, state], ?_⟩
  · change fingerprint z A = if (state z A).1 = 0 then (state z A).2 else 0
    induction A using Multiset.induction_on with
    | empty => simp [state, fingerprint]
    | cons a A ih =>
      rw [(stream z a A A).2.1, ih]
      by_cases h : z = a <;> by_cases hc : A.count z = 0 <;> simp [state, h, hc]
  · intro a ha; change state z (A.erase a) = if z = a then _ else _
    have hs : s = state z (a ::ₘ A.erase a) := by rw [Multiset.cons_erase ha]
    rw [hs]; by_cases h : z = a <;> simp [state, h, sub_ne_zero.mpr]

end MathlibExt.MultisetProductTests
