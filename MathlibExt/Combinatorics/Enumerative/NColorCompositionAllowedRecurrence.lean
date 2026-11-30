/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.NColorCompositionBinomialSum
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Recurrence for compositions with two consecutive colors

For $b \ge 1$ and integer $n \ge 2$, count the $n$-color compositions using only colors $b$
and $b+1$ by looking at the leading part. If its size exceeds its color, shorten it by one.
Otherwise remove it, according to whether its color is $b$ or $b+1$. This gives a bijection
with the disjoint sum of the composition types of sizes $n-1$, $n-b$ and $n-b-1$.
A negative size has no compositions, and the empty composition has size zero. The lower
bound $n \ge 2$ ensures that a composition of size $n-1$ has a part to lengthen.

## References

* Brian Hopkins and Hua Wang, *Allowing or Prohibiting Two Consecutive Colors in n-Color
  Compositions*, Journal of Integer Sequences 27 (2024), Article 24.7.8, pp. 1–16,
  Proposition 1, p. 3. https://cs.uwaterloo.ca/journals/JIS/VOL27/Hopkins/hopkins8.pdf
* Brian Hopkins and Hua Wang, *Restricted color n-color compositions*, Journal of Combinatorics
  12 (2021), no. 2, pp. 355–377, Theorem 2.1, p. 357. Its last-part argument is used here with
  the first part instead.
* The first-part split generalizes `leadingEquiv` in
  `MathlibExt.Combinatorics.Enumerative.NColorCompositionBinomialSum` from $b=1$.
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

/-- **Integer extension of the count of n-color compositions with two consecutive colors.** For
a natural number $b$, this is the function from the integers to the integers that sends
$n \ge 0$ to $\operatorname{cco}_{b,b+1}(n)$, the number of $n$-color compositions of $n$ in
which every part has color $b$ or $b+1$, and sends every $n < 0$ to $0$. -/
@[expose] public noncomputable def ccoAllowedZ (b : ℕ) (n : ℤ) : ℤ :=
  if 0 ≤ n then (ccoAllowed b n.toNat : ℤ) else 0

/-- **Count at a natural size.** The integer extension agrees with the natural count at
nonnegative sizes. -/
public theorem ccoAllowedZ_natCast (b n : ℕ) : ccoAllowedZ b n = ccoAllowed b n := by
  simp [ccoAllowedZ]

/-- **Count at a negative size.** A negative size contributes zero to the integer extension. -/
public theorem ccoAllowedZ_of_neg (b : ℕ) {n : ℤ} (hn : n < 0) : ccoAllowedZ b n = 0 := by
  simp [ccoAllowedZ, not_le.mpr hn]

-- Keep signed weights in the fibers so a negative residual weight has no inhabitants.
private def SignedAllowed (b : ℕ) (n : ℤ) : Type :=
  {l : List (ℕ × ℕ) //
    (∀ pc ∈ l, 1 ≤ pc.2 ∧ pc.2 ≤ pc.1 ∧ (pc.2 = b ∨ pc.2 = b + 1)) ∧
      ((l.map Prod.fst).sum : ℤ) = n}

private theorem signedAllowed_length_le {b : ℕ} {n : ℤ} (p : SignedAllowed b n) :
    p.val.length ≤ n.toNat := by
  have h := List.length_le_sum_of_one_le (p.val.map Prod.fst) (by
    intro k hk
    obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hk
    exact (p.property.1 pc hpc).1.trans (p.property.1 pc hpc).2.1)
  rw [List.length_map] at h
  have hs := p.property.2
  omega

private theorem signedAllowed_finite (b : ℕ) (n : ℤ) : Finite (SignedAllowed b n) := by
  let A := Fin (n.toNat + 1) × Fin (n.toNat + 1)
  let code (p : SignedAllowed b n) : Σ m : Fin (n.toNat + 1), Fin (m : ℕ) → A :=
    ⟨⟨p.val.length, Nat.lt_succ_of_le (signedAllowed_length_le p)⟩, fun i => by
      have hi := List.getElem_mem (l := p.val) i.isLt
      have hc := (p.property.1 _ hi).2.1
      have hk := List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.fst) hi)
      have hs := p.property.2
      exact (⟨p.val[i.val].1, by omega⟩, ⟨p.val[i.val].2, by omega⟩)⟩
  refine Finite.of_injective code fun p q h => Subtype.ext ?_
  let decode (s : Σ m : Fin (n.toNat + 1), Fin (m : ℕ) → A) : List (ℕ × ℕ) :=
    List.ofFn fun i => ((s.2 i).1.val, (s.2 i).2.val)
  simpa only [decode, code, Prod.eta, List.ofFn_getElem] using congrArg decode h

private theorem ccoAllowedZ_eq_signed_card (b : ℕ) (n : ℤ) :
    ccoAllowedZ b n = (Nat.card (SignedAllowed b n) : ℤ) := by
  by_cases hn : 0 ≤ n
  · have he : ColorCompAllowed b n.toNat ≃ SignedAllowed b n :=
      Equiv.subtypeEquivRight fun l => and_congr_right' (by
        rw [← Int.natCast_inj, Int.toNat_of_nonneg hn])
    rw [ccoAllowedZ, ite_eq_left hn, ccoAllowed, Nat.card_congr he]
  · have : IsEmpty (SignedAllowed b n) := ⟨fun p => hn (p.property.2 ▸ Int.natCast_nonneg _)⟩
    rw [ccoAllowedZ_of_neg b (lt_of_not_ge hn), Nat.card_of_isEmpty, Nat.cast_zero]

/-- **Count at size zero.** The empty composition is the only composition of size zero,
regardless of the choice of allowed colors. -/
public theorem ccoAllowedZ_zero (b : ℕ) : ccoAllowedZ b 0 = 1 := by
  let : Unique (SignedAllowed b 0) :=
    { default := ⟨[], by simp⟩
      uniq p := Subtype.ext (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
        (signedAllowed_length_le p))) }
  rw [ccoAllowedZ_eq_signed_card, Nat.card_unique, Nat.cast_one]

private def cutAllowedHead {b : ℕ} {n : ℤ} (hn : 2 ≤ n) : SignedAllowed b n →
    SignedAllowed b (n - 1) ⊕ (SignedAllowed b (n - b) ⊕ SignedAllowed b (n - b - 1))
  | ⟨[], h⟩ => False.elim (by simp at h; omega)
  | ⟨(k, c) :: l, h⟩ => by
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, Nat.cast_add] at h
    obtain ⟨⟨⟨hc, hck, hcolor⟩, hl⟩, hs⟩ := h
    if hkc : k = c then
      if hcb : c = b then
        exact .inr (.inl ⟨l, hl, by omega⟩)
      else
        exact .inr (.inr ⟨l, hl, by omega⟩)
    else
      exact .inl ⟨(k - 1, c) :: l, by
        simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, Nat.cast_add]
        exact ⟨⟨⟨hc, by omega, hcolor⟩, hl⟩, by omega⟩⟩

private def lengthenAllowedHead {b : ℕ} {n : ℤ} (hn : 2 ≤ n) :
    SignedAllowed b (n - 1) → SignedAllowed b n
  | ⟨[], h⟩ => False.elim (by simp at h; omega)
  | ⟨(k, c) :: l, h⟩ => ⟨(k + 1, c) :: l, by
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_one] at h ⊢
    obtain ⟨⟨⟨hc, hck, hcolor⟩, hl⟩, hs⟩ := h
    exact ⟨⟨⟨hc, hck.trans (Nat.le_succ k), hcolor⟩, hl⟩, by omega⟩⟩

private def consExactColor {b c : ℕ} {m n : ℤ} (hc : 1 ≤ c) (hcolor : c = b ∨ c = b + 1)
    (p : SignedAllowed b m) (hm : m = n - c) : SignedAllowed b n :=
  ⟨(c, c) :: p.val, by
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, Nat.cast_add]
    exact ⟨⟨⟨hc, le_rfl, hcolor⟩, p.property.1⟩, by have := p.property.2; omega⟩⟩

private def restoreAllowedHead {b : ℕ} {n : ℤ} (hb : 1 ≤ b) (hn : 2 ≤ n) :
    SignedAllowed b (n - 1) ⊕ (SignedAllowed b (n - b) ⊕ SignedAllowed b (n - b - 1)) →
    SignedAllowed b n
  | .inl p => lengthenAllowedHead hn p
  | .inr (.inl p) => consExactColor hb (Or.inl rfl) p rfl
  | .inr (.inr p) => consExactColor (Nat.le_succ_of_le hb) (Or.inr rfl) p (by omega)

private def allowedHeadEquiv {b : ℕ} {n : ℤ} (hb : 1 ≤ b) (hn : 2 ≤ n) :
    SignedAllowed b n ≃
      SignedAllowed b (n - 1) ⊕ (SignedAllowed b (n - b) ⊕ SignedAllowed b (n - b - 1)) where
  toFun := cutAllowedHead hn
  invFun := restoreAllowedHead hb hn
  left_inv := by
    rintro ⟨l, h⟩
    cases l with
    | nil => simp at h; omega
    | cons p l =>
      obtain ⟨k, c⟩ := p
      have hpart := h.1 (k, c) (by simp)
      by_cases hkc : k = c
      · subst k
        rcases hpart.2.2 with rfl | rfl <;> apply Subtype.ext <;>
          simp [cutAllowedHead, restoreAllowedHead, consExactColor]
      · apply Subtype.ext
        simp [cutAllowedHead, restoreAllowedHead, lengthenAllowedHead, hkc,
          Nat.sub_add_cancel (hpart.1.trans hpart.2.1)]
  right_inv := by
    rintro (⟨l, h⟩ | ⟨l, h⟩ | ⟨l, h⟩)
    · cases l with
      | nil => simp at h; omega
      | cons p l =>
        obtain ⟨k, c⟩ := p
        have hc : c ≤ k := (h.1 (k, c) (by simp)).2.1
        simp [restoreAllowedHead, lengthenAllowedHead, cutAllowedHead, show k + 1 ≠ c by omega]
    · simp [restoreAllowedHead, consExactColor, cutAllowedHead]
    · simp [restoreAllowedHead, consExactColor, cutAllowedHead]

/-- **Recurrence for n-color compositions with two consecutive colors.** Fix a natural number
$b \ge 1$. For an integer $m$, let $c(m)$ be the number of $n$-color compositions of $m$ in
which every part has color $b$ or $b+1$ when $m \ge 0$, and $c(m) = 0$ when $m < 0$. Then for
every integer $n \ge 2$,
$$c(n) = c(n-1) + c(n-b) + c(n-b-1).$$

The source states the recurrence for positive $n$, but it fails at $n = 1$: for $b = 1$ the
left side is $1$ and the right side is $2$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Proposition 1. -/
public theorem ccoAllowedZ_recurrence (b : ℕ) (hb : 1 ≤ b)
    (n : ℤ) (hn : 2 ≤ n) :
    ccoAllowedZ b n = ccoAllowedZ b (n - 1) +
      ccoAllowedZ b (n - b) + ccoAllowedZ b (n - b - 1) := by
  have (m : ℤ) : Finite (SignedAllowed b m) := signedAllowed_finite b m
  simp only [ccoAllowedZ_eq_signed_card, Nat.card_congr (allowedHeadEquiv hb hn), Nat.card_sum,
    Nat.cast_add, add_assoc]

end MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted
