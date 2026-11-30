/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ShannonBounds/BaseC21CosetData.lean` (shannon-capacity-lean,
https://github.com/spectra-research/shannon-capacity-lean, revision
aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65): the 26-point quotient code and the coset words
`(u, v, 2v + y, 2u + z)`, used here as `quotientCode` and `encode`.
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/

module

public import MathlibExt.Combinatorics.Coding.CycleCode
import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyThreeAlphabet
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Codes for the twenty-one- and twenty-three-cycles

For the 21-cycle, a 26-coset code of size 11466 in length four gives a product code in
length 4096. For the 23-cycle, the coordinatewise interval expansion gives a code of size
16501 in length four and hence a product code in length 2048. In each case the requested
cardinality is the natural part of the final BPZ profile's code coordinate, and is attained by
trimming the product code. The construction does not realize the profiles as valid tuples.

## References

* Pjotr Buys, Sven Polak and Jeroen Zuiddam, *Lean-verified lower bounds for the Shannon capacity
  of odd cycles*, arXiv:2607.29681v1 (2026), §2, Theorem 1 (the profile formula), and §3,
  "The cycle C21" and "The cycle C23" (the profiles and squaring schedules).
* Yu Gao, *A Recursive Construction Improving the Lower Bound on the Shannon Capacity of $C_7$*,
  arXiv:2607.27869 (2026), Lemma 4, for the profile product used by BPZ.
* The BPZ authors' accompanying Lean formalization, revision
  `aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65` of
  https://github.com/spectra-research/shannon-capacity-lean: `ShannonBounds/BaseC21CosetData.lean`
  for the 26-coset code and `ShannonBounds/BaseC23CosetData.lean` for the interval expansion.

-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

/-- **BPZ profiles.** A BPZ profile is an arbitrary quadruple of integers, called its code,
pairs, auxiliary and neutral coordinates: the four integer coordinates propagated by the
valid-tuple product of Buys, Polak and Zuiddam. No validity condition is imposed on the
quadruple.

Source: BPZ, arXiv:2607.29681, valid-tuple profiles. -/
structure BPZProfile where
  code : ℤ
  pairs : ℤ
  auxiliary : ℤ
  neutral : ℤ
  deriving DecidableEq, Repr

/-- **Product of BPZ profiles.** For $i = 1, 2$ let $p_i = (c_i, \pi_i, a_i, z_i)$ be a BPZ
profile, with integer code, pairs, auxiliary and neutral coordinates. The product $p_1 \star p_2$
is the BPZ profile with code coordinate $(c_1 - \pi_1)(c_2 - \pi_2) + a_1 \pi_2 + \pi_1 a_2$,
pairs coordinate $z_1 \pi_2 + \pi_1 z_2$, auxiliary coordinate $a_1 a_2$ and neutral coordinate
$z_1 z_2 + (a_1 - z_1)(a_2 - z_2)$.

The product is arithmetic on the four coordinates only; it does not supply an independent set.

Source: BPZ, arXiv:2607.29681, the profile product. -/
def BPZProfile.star (p₁ p₂ : BPZProfile) : BPZProfile where
  code :=
    (p₁.code - p₁.pairs) * (p₂.code - p₂.pairs) +
      p₁.auxiliary * p₂.pairs + p₁.pairs * p₂.auxiliary
  pairs := p₁.neutral * p₂.pairs + p₁.pairs * p₂.neutral
  auxiliary := p₁.auxiliary * p₂.auxiliary
  neutral :=
    p₁.neutral * p₂.neutral +
      (p₁.auxiliary - p₁.neutral) * (p₂.auxiliary - p₂.neutral)

/-- **Iterated squaring of BPZ profiles.** Write $\star$ for the BPZ profile product. For a
natural number $k$ and a BPZ profile $p$, the $k$-fold iterated square $S_k(p)$ is defined by
$S_0(p) = p$ and $S_{k+1}(p) = S_k(p \star p)$; that is, $S_k(p)$ is obtained from $p$ by
squaring $k$ times under $\star$.

Source: BPZ, arXiv:2607.29681, iterated profile products. -/
def bpzProfileSquareIter : ℕ → BPZProfile → BPZProfile
  | 0, p => p
  | k + 1, p => bpzProfileSquareIter k (p.star p)

/-- **Buys–Polak–Zuiddam one-block profile for the 21-cycle.** This is the Buys–Polak–Zuiddam
(BPZ) profile whose code, pairs, auxiliary and neutral coordinates are $11441$, $10$,
$11441$ and $11398$.

Only these four integers are recorded, not BPZ's four-dimensional construction behind them.

Source: BPZ, arXiv:2607.29681, twenty-one-cycle construction. -/
def bpzC21Pi1 : BPZProfile := ⟨11441, 10, 11441, 11398⟩
/-- **Buys–Polak–Zuiddam 1024-block profile for the 21-cycle.** Let $p_0$ be the one-block
21-cycle profile, whose code, pairs, auxiliary and neutral coordinates are $11441$, $10$,
$11441$ and $11398$, and let $p_{j+1} = p_j \star p_j$, where $\star$ is the
Buys–Polak–Zuiddam (BPZ) profile product. This profile is $p_{10}$, the result of squaring
$p_0$ ten times.

Source: BPZ, arXiv:2607.29681, twenty-one-cycle construction. -/
def bpzC21Pi1024 : BPZProfile := bpzProfileSquareIter 10 bpzC21Pi1


private def quotientCode : Finset (ZMod 21 × ZMod 21) :=
  {(0, 2), (1, 19), (2, 15), (3, 6), (3, 10), (4, 2), (5, 19), (6, 15),
    (7, 7), (7, 11), (8, 3), (9, 20), (10, 16), (11, 8), (11, 12), (12, 4),
    (13, 0), (14, 17), (15, 13), (16, 5), (16, 9), (17, 1), (18, 18), (19, 14),
    (20, 6), (20, 10)}

private abbrev Near (x : ZMod 21) : Prop := x = -1 ∨ x = 0 ∨ x = 1

private abbrev WideNear (x : ZMod 21) : Prop :=
  x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3

private theorem wideNear_sub (x y : ZMod 21) (hx : Near x) (hy : Near y) :
    WideNear (x - 2 * y) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide +kernel

private theorem quotient_separated :
    ∀ p ∈ quotientCode, ∀ q ∈ quotientCode,
      WideNear (p.1 - q.1) → WideNear (p.2 - q.2) → p = q := by
  decide +kernel

private theorem quotient_card : quotientCode.card = 26 := by
  decide +kernel

private def encode (p : (ZMod 21 × ZMod 21) × (ZMod 21 × ZMod 21)) :
    Fin 4 → ZMod 21 := ![p.2.1, p.2.2, 2 * p.2.2 + p.1.1, 2 * p.2.1 + p.1.2]

private theorem encode_injective : Function.Injective encode := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [encode, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at h0 h1 h2 h3
  have hy : p.1.1 = q.1.1 := add_left_cancel (h1 ▸ h2)
  have hz : p.1.2 = q.1.2 := add_left_cancel (h0 ▸ h3)
  exact Prod.ext (Prod.ext hy hz) (Prod.ext h0 h1)

private def baseCode : Finset (Fin 4 → ZMod 21) :=
  (quotientCode ×ˢ (Finset.univ ×ˢ Finset.univ)).image encode

private theorem base_card : baseCode.card = 11466 := by
  rw [baseCode, Finset.card_image_of_injective _ encode_injective,
    Finset.card_product, Finset.card_product, quotient_card]
  decide +kernel

private theorem base_independent : IsCycleCode 21 baseCode := by
  rintro _ ⟨a, ha, b, hb, rfl⟩ h
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  have hy : WideNear (p.1.1 - q.1.1) := by
    have ht := wideNear_sub _ _ (h 2) (h 1)
    convert ht using 1
    simp [encode]
    ring
  have hz : WideNear (p.1.2 - q.1.2) := by
    have ht := wideNear_sub _ _ (h 3) (h 0)
    convert ht using 1
    simp [encode]
    ring
  have hpq := quotient_separated p.1 (Finset.mem_product.mp hp).1
    q.1 (Finset.mem_product.mp hq).1 hy hz
  have hd : ∀ d : ZMod 21, Near d → Near (2 * d) → d = 0 := by decide +kernel
  have hu : p.2.1 = q.2.1 := by
    have h0 : Near (p.2.1 - q.2.1) := h 0
    have h3 : Near (2 * (p.2.1 - q.2.1)) := by
      convert (h 3 : Near ((encode p - encode q) 3)) using 1
      simp [encode, hpq]
      ring
    exact sub_eq_zero.mp (hd _ h0 h3)
  have hv : p.2.2 = q.2.2 := by
    have h1 : Near (p.2.2 - q.2.2) := h 1
    have h2 : Near (2 * (p.2.2 - q.2.2)) := by
      convert (h 2 : Near ((encode p - encode q) 2)) using 1
      simp [encode, hpq]
      ring
    exact sub_eq_zero.mp (hd _ h1 h2)
  have he : p = q := Prod.ext hpq (Prod.ext hu hv)
  simp [he]

private theorem target_le_product : bpzC21Pi1024.code.toNat ≤ 11466 ^ 1024 := by
  decide +kernel

-- Repeat an independent code in disjoint blocks, then trim to the desired size.
private theorem exists_cycleCode_card_of_le_pow {q n k M : ℕ}
    (B : Finset (Fin n → ZMod q)) (hB : IsCycleCode q B) (hM : M ≤ B.card ^ k) :
    ∃ A : Finset (Fin (k * n) → ZMod q), IsCycleCode q A ∧ A.card = M := by
  classical
  let : Fintype (Fin k → {w // w ∈ B}) := Fintype.ofFinite _
  let flatten (f : Fin k → {w // w ∈ B}) (i : Fin (k * n)) : ZMod q :=
    let p := finProdFinEquiv.symm i
    (f p.1).1 p.2
  have hsep (f g : Fin k → {w // w ∈ B})
      (h : ∀ i, flatten f i - flatten g i = -1 ∨ flatten f i - flatten g i = 0 ∨
        flatten f i - flatten g i = 1) : f = g := by
    funext b
    apply Subtype.ext
    apply (isCycleCode_iff_eq_of_confusable.mp hB) _ (f b).2 _ (g b).2
    intro j
    simpa only [flatten, Equiv.symm_apply_apply] using h (finProdFinEquiv (b, j))
  have hinj : Function.Injective flatten := by
    intro f g h
    exact hsep f g (fun i => Or.inr (Or.inl (sub_eq_zero.mpr (congrFun h i))))
  let P := Finset.univ.image flatten
  have hcard : P.card = B.card ^ k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_eq_nat_card,
      Nat.card_fun, Nat.card_eq_finsetCard, Nat.card_fin]
  obtain ⟨A, hA, hcardA⟩ := Finset.exists_subset_card_eq (hcard ▸ hM)
  refine ⟨A, isCycleCode_iff_eq_of_confusable.mpr ?_, hcardA⟩
  intro a ha b hb hab
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (hA ha)
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (hA hb)
  exact congrArg flatten (hsep f g hab)

/-- **Buys–Polak–Zuiddam code for the 21-cycle in length 4096.** Let $c$ be the code coordinate
of BPZ's final twenty-one-cycle profile after ten squarings, and let $M = \max(c, 0)$. There is
a finite set of words of length $4096$ over $\mathbb{Z}/21\mathbb{Z}$ that is an independent
code for the $21$-cycle and has exactly $M$ elements.

Source: BPZ, arXiv:2607.29681, twenty-one-cycle construction in dimension 4096. -/
theorem bpz2026CycleTwentyOneConstruction :
  ∃ A : Finset (Fin 4096 → ZMod 21), IsCycleCode 21 A ∧ A.card = bpzC21Pi1024.code.toNat
    := by
  apply exists_cycleCode_card_of_le_pow (k := 1024) baseCode base_independent
  rw [base_card]
  exact target_le_product

/-- **Buys–Polak–Zuiddam one-block profile for the 23-cycle.** This is the Buys–Polak–Zuiddam
(BPZ) profile whose code, pairs, auxiliary and neutral coordinates are $16466$, $30$,
$16466$ and $16323$.

Only these four integers are recorded, not BPZ's four-dimensional construction behind them.

Source: BPZ, arXiv:2607.29681, twenty-three-cycle construction. -/
def bpzC23Pi1 : BPZProfile := ⟨16466, 30, 16466, 16323⟩
/-- **Buys–Polak–Zuiddam 512-block profile for the 23-cycle.** Let $p_0$ be the one-block
23-cycle profile, whose code, pairs, auxiliary and neutral coordinates are $16466$, $30$,
$16466$ and $16323$, and let $p_{j+1} = p_j \star p_j$, where $\star$ is the
Buys–Polak–Zuiddam (BPZ) profile product. This profile is $p_9$, the result of squaring
$p_0$ nine times.

Source: BPZ, arXiv:2607.29681, twenty-three-cycle construction. -/
def bpzC23Pi512 : BPZProfile := bpzProfileSquareIter 9 bpzC23Pi1

private def liftLetter (a : ZMod 21) : Finset (ZMod 23) :=
  Finset.univ.filter fun b => bpzC23Project b = a

private def liftWord (w : Fin 4 → ZMod 21) : Finset (Fin 4 → ZMod 23) :=
  Fintype.piFinset fun i => liftLetter (w i)

private theorem mem_liftWord {a : Fin 4 → ZMod 21} {b : Fin 4 → ZMod 23} :
    b ∈ liftWord a ↔ ∀ i, bpzC23Project (b i) = a i := by
  simp [liftWord, liftLetter, Fintype.mem_piFinset]

private theorem project_succ : ∀ b : ZMod 23,
    Near (bpzC23Project (b + 1) - bpzC23Project b) ∧
      Near (bpzC23Project b - bpzC23Project (b + 1)) ∧
      bpzC23Project (b + 1) ≠ bpzC23Project b := by
  decide +kernel

-- Confusability projects to the smaller cycle and reduces to equality within a fiber.
private theorem project_confusable (a b : ZMod 23) (h : a - b = -1 ∨ a - b = 0 ∨ a - b = 1) :
    Near (bpzC23Project a - bpzC23Project b) ∧ (bpzC23Project a = bpzC23Project b → a = b) := by
  rcases h with h | h | h
  · have h' : b - a = 1 := by rw [← neg_sub, h, neg_neg]
    have he : b = a + 1 := (sub_eq_iff_eq_add.mp h').trans (add_comm _ _)
    subst b
    exact ⟨(project_succ a).2.1, fun hEq => ((project_succ a).2.2 hEq.symm).elim⟩
  · have he := sub_eq_zero.mp h
    subst b
    simp [Near]
  · have he : a = b + 1 := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    subst a
    exact ⟨(project_succ b).1, fun hEq => ((project_succ b).2.2 hEq).elim⟩

private def base23Code : Finset (Fin 4 → ZMod 23) := baseCode.biUnion liftWord

private theorem liftWord_biUnion_isCycleCode (C : Finset (Fin 4 → ZMod 21))
    (hC : IsCycleCode 21 C) : IsCycleCode 23 (C.biUnion liftWord) := by
  apply isCycleCode_iff_eq_of_confusable.mpr
  intro a ha b hb h
  obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨y, hy, hby⟩ := Finset.mem_biUnion.mp hb
  have hxy := (isCycleCode_iff_eq_of_confusable.mp hC) x hx y hy fun i => by
    simpa only [mem_liftWord.mp hax i, mem_liftWord.mp hby i] using
      (project_confusable _ _ (h i)).1
  subst y
  funext i
  exact (project_confusable _ _ (h i)).2
    ((mem_liftWord.mp hax i).trans (mem_liftWord.mp hby i).symm)

private def letterWeight (a : ZMod 21) : ℕ := if a = 0 ∨ a = 20 then 2 else 1

private theorem liftLetter_card (a : ZMod 21) : (liftLetter a).card = letterWeight a := by
  revert a
  decide +kernel

private def cosetFactor (z : ZMod 21) : ℕ :=
  ∑ u : ZMod 21, letterWeight u * letterWeight (2 * u + z)

-- In a coset indexed by `(y,z)`, the multiplicities at coordinates `(0,3)` depend only
-- on `u`, and those at `(1,2)` depend only on `v`. The coset sum therefore factors.
private theorem coset_lift_count (p : ZMod 21 × ZMod 21) :
    (∑ uv : ZMod 21 × ZMod 21, (liftWord (encode (p, uv))).card) =
      cosetFactor p.2 * cosetFactor p.1 := by
  rw [← Finset.univ_product_univ, Finset.sum_product]
  unfold cosetFactor
  rw [Finset.sum_mul]
  simp only [liftWord, Fintype.card_piFinset, Fin.prod_univ_four, liftLetter_card, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  change letterWeight u * letterWeight v * letterWeight (2 * v + p.1) *
    letterWeight (2 * u + p.2) =
      (letterWeight u * letterWeight (2 * u + p.2)) * (letterWeight v * letterWeight (2 * v + p.1))
  ac_rfl

private theorem expanded_count :
    (∑ p ∈ quotientCode, cosetFactor p.2 * cosetFactor p.1) = 16501 := by
  decide +kernel

private theorem base23_card : base23Code.card = 16501 := by
  have hdisjoint : (baseCode : Set (Fin 4 → ZMod 21)).PairwiseDisjoint liftWord := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun {w} hx hy => hxy (funext fun i => ?_)
    exact (mem_liftWord.mp hx i).symm.trans (mem_liftWord.mp hy i)
  rw [base23Code, Finset.card_biUnion hdisjoint, baseCode,
    Finset.sum_image (fun _ _ _ _ h => encode_injective h), Finset.sum_product,
    Finset.univ_product_univ]
  simp_rw [coset_lift_count]
  exact expanded_count

/-- **Buys–Polak–Zuiddam code for the 23-cycle in length 2048.** Let $c$ be the code coordinate
of BPZ's final twenty-three-cycle profile after nine squarings, and let $M = \max(c, 0)$. There
is a finite set of words of length $2048$ over $\mathbb{Z}/23\mathbb{Z}$ that is an independent
code for the $23$-cycle and has exactly $M$ elements.

Source: BPZ, arXiv:2607.29681, twenty-three-cycle construction in dimension 2048. -/
theorem bpz2026CycleTwentyThreeConstruction :
    ∃ A : Finset (Fin 2048 → ZMod 23), IsCycleCode 23 A ∧ A.card = bpzC23Pi512.code.toNat := by
  have hbase : IsCycleCode 23 base23Code := liftWord_biUnion_isCycleCode _ base_independent
  apply exists_cycleCode_card_of_le_pow (k := 512) base23Code hbase
  rw [base23_card]
  decide +kernel

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
