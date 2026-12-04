/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import MathlibExt.Combinatorics.Enumerative.RestrictedCombinations
public import MathlibExt.NumberTheory.Recurrences.HonsbergerFibonacciP
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Elab.Tactic.Omega

/-!
# Counting strongly restricted permutations

For natural numbers `m`, `j`, `i`, `r`, and `k` with `1 ≤ j` and `r < m`, permutations of
`Fin (i * m + r)` with displacements in `{-m, 0, j * m}` act independently on each residue
class modulo `m`. In a nonempty class, the first position is either fixed or starts a cycle
of length `j + 1` with exactly one excedance. Removing the first block gives the Fibonacci
recurrence for the total count and the `(1, j + 1)`-bonacci polynomial recurrence for the
count by number of excedances. The count with exactly `k` excedances is the coefficient of
`X ^ k` in the product of the residue-class polynomials. Both counts use the same
`fixedEquiv`, `jumpEquiv`, and `multiplePermEquiv` decompositions in this module.

For the restricted-combination bijection, a positive jump marks the start of its cycle.
The marked starts reconstruct the permutation in each residue class, and combining the
classes identifies them with the comb starts of a restricted-overlap tiling.

## References

* Michael A. Allen, *Connections Between Combinations Without Specified Separations and
  Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
  Sequences 28 (2025), Article 25.3.7, Section 3.2, Theorem 13 and Corollary 14,
  equations (7) and (8).
* Michael A. Allen, *On a Two-Parameter Family of Generalizations of Pascal's Triangle*,
  Journal of Integer Sequences 25 (2022), Article 22.9.8, Corollaries 10 and 11 (the
  residue-class enumeration of restricted combinations used in the published proof).
* Kenneth Edwards and Michael A. Allen, *Strongly restricted permutations and tiling with
  fences*, Discrete Applied Mathematics 187 (2015), 82–90 (the fence bijection recalled as
  Lemma 12 in Allen's 2025 paper).
-/

namespace MetaMathlibExt

private def LineStep (j x y : ℕ) : Prop := y + 1 = x ∨ y = x ∨ y = x + j

private abbrev LinePerm (j n : ℕ) :=
  {p : Equiv.Perm (Fin n) // ∀ x : Fin n, LineStep j x (p x)}

private theorem lineStep_add_iff (j k x y : ℕ) :
    LineStep j (k + x) (k + y) ↔ LineStep j x y := by
  unfold LineStep
  omega

private theorem first_fixed_or_jump {j n : ℕ} (p : LinePerm j n) (hn : 0 < n) :
    (p.val ⟨0, hn⟩).val = 0 ∨ (p.val ⟨0, hn⟩).val = j := by
  have h := p.property ⟨0, hn⟩
  simp only [LineStep, Nat.zero_add] at h
  omega

-- For a nonfixed first point, surjectivity forces each downward step in order:
-- the preimage of `t < j` is neither `t` (whose image is known) nor `t - j`.
private theorem first_cycle {j n : ℕ} (p : LinePerm j n) (hn : 0 < n)
    (h0 : (p.val ⟨0, hn⟩).val = j) (t : ℕ) (ht : t < j) :
    (p.val ⟨t + 1, by have := (p.val ⟨0, hn⟩).isLt; omega⟩).val = t := by
  have hjn : j < n := h0 ▸ (p.val ⟨0, hn⟩).isLt
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    obtain ⟨y, hy⟩ := p.val.surjective ⟨t, by omega⟩
    have hy' : (p.val y).val = t := congrArg Fin.val hy
    have h := p.property y
    unfold LineStep at h
    have hyval : y.val = t + 1 := by
      rcases h with h | h | h
      · omega
      · have hyt : y.val = t := by omega
        by_cases ht0 : t = 0
        · have : y = ⟨0, hn⟩ := Fin.ext (show y.val = 0 by omega)
          rw [this, h0] at hy'
          omega
        · have ht' : t - 1 < j := by omega
          have hh := ih (t - 1) (by omega) ht'
          have he : y = ⟨t - 1 + 1, by omega⟩ := Fin.ext (show y.val = t - 1 + 1 by omega)
          rw [he, hh] at hy'
          omega
      · omega
    exact (congrArg (fun x => (p.val x).val) (Fin.ext hyval : y = ⟨t + 1, by omega⟩)).symm.trans
      hy'

private def identityLine (j n : ℕ) : LinePerm j n :=
  ⟨Equiv.refl _, fun _ => Or.inr (Or.inl rfl)⟩

-- The cycle sends 0 to j and every successor to its predecessor.
private def cycleLine (j : ℕ) : LinePerm j (j + 1) where
  val :=
    { toFun := fun x => ⟨if x.val = 0 then j else x.val - 1, by split <;> omega⟩
      invFun := fun x => ⟨if x.val = j then 0 else x.val + 1, by split <;> omega⟩
      left_inv := fun x => Fin.ext (by dsimp; split <;> split <;> omega)
      right_inv := fun x => Fin.ext (by dsimp; split <;> split <;> omega) }
  property x := by
    unfold LineStep
    change (if x.val = 0 then j else x.val - 1) + 1 = x.val ∨
      (if x.val = 0 then j else x.val - 1) = x.val ∨
      (if x.val = 0 then j else x.val - 1) = x.val + j
    split <;> omega

private def splitLine {k l n : ℕ} (h : k + l = n) : Fin k ⊕ Fin l ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

@[simp] private theorem splitLine_left_val {k l n : ℕ} (h : k + l = n) (x : Fin k) :
    (splitLine h (.inl x)).val = x.val := rfl

@[simp] private theorem splitLine_right_val {k l n : ℕ} (h : k + l = n) (x : Fin l) :
    (splitLine h (.inr x)).val = k + x.val := rfl

-- Gluing a prescribed prefix to a tail is a bijection onto the permutations
-- that agree with the prefix. Surjectivity of the prefix keeps the tail invariant.
private noncomputable def appendLine {j k l n : ℕ} (h : k + l = n) (p : LinePerm j k) :
    LinePerm j l ≃ {q : LinePerm j n // ∀ x : Fin k,
      q.val (splitLine h (.inl x)) = splitLine h (.inl (p.val x))} := by
  let e := splitLine h
  let glue (q : LinePerm j l) : LinePerm j n :=
    ⟨e.permCongr (Equiv.sumCongr p.val q.val), by
      intro x
      obtain ⟨y | y, rfl⟩ := e.surjective x
      · simpa [e, Equiv.sumCongr_apply] using p.property y
      · simpa [e, Equiv.sumCongr_apply, lineStep_add_iff] using q.property y⟩
  let f (q : LinePerm j l) : {q : LinePerm j n // ∀ x : Fin k,
      q.val (e (.inl x)) = e (.inl (p.val x))} :=
    ⟨glue q, fun x => by simp [glue, Equiv.sumCongr_apply]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hx := congrArg (fun q => q.val.val (e (.inr x))) hq
    apply Sum.inr.inj
    apply e.injective
    simpa [f, glue, Equiv.sumCongr_apply] using hx
  · intro q
    have htail (x : Fin l) : ∃ y : Fin l, q.val.val (e (.inr x)) = e (.inr y) := by
      obtain ⟨y | y, hy⟩ := e.surjective (q.val.val (e (.inr x)))
      · obtain ⟨z, rfl⟩ := p.val.surjective y
        have hz := q.val.val.injective (hy.symm.trans (q.property z).symm)
        cases e.injective hz
      · exact ⟨y, hy.symm⟩
    let tail (x : Fin l) := (htail x).choose
    have htail' (x : Fin l) : q.val.val (e (.inr x)) = e (.inr (tail x)) :=
      (htail x).choose_spec
    have htailInj : Function.Injective tail := by
      intro a b hab
      apply Sum.inr.inj
      apply e.injective
      apply q.val.val.injective
      rw [htail', htail', hab]
    let tailPerm := Equiv.ofBijective tail ⟨htailInj, Finite.surjective_of_injective htailInj⟩
    have hstep (x : Fin l) : LineStep j x (tailPerm x) := by
      have hx := q.val.property (e (.inr x))
      rw [htail' x] at hx
      change LineStep j x (tail x)
      simpa [e, lineStep_add_iff] using hx
    refine ⟨⟨tailPerm, hstep⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨y | y, rfl⟩ := e.surjective x
    · simpa [f, glue, Equiv.sumCongr_apply] using (q.property y).symm
    · change e.permCongr (Equiv.sumCongr p.val tailPerm) (e (.inr y)) = q.val.val (e (.inr y))
      rw [Equiv.permCongr_apply, e.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
      exact (htail' y).symm

private def FixesFirst {j n : ℕ} (hn : 0 < n) (p : LinePerm j n) : Prop :=
  (p.val ⟨0, hn⟩).val = 0

private noncomputable def fixedEquiv (j n : ℕ) (hn : 0 < n) :
    LinePerm j (n - 1) ≃ {p : LinePerm j n // FixesFirst hn p} :=
  (appendLine (show 1 + (n - 1) = n by omega) (identityLine j 1)).trans <|
    Equiv.subtypeEquivRight fun p => by
      constructor
      · intro h
        exact congrArg Fin.val (h 0)
      · intro h x
        apply Fin.ext
        have hx : x = 0 := Subsingleton.elim _ _
        subst x
        exact h

private noncomputable def jumpEquiv {j n : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    LinePerm j (n - (j + 1)) ≃ {p : LinePerm j n // ¬ FixesFirst (by omega) p} :=
  (appendLine (show j + 1 + (n - (j + 1)) = n by omega) (cycleLine j)).trans <|
    Equiv.subtypeEquivRight fun p => by
      let hn : 0 < n := by omega
      change _ ↔ ¬ FixesFirst hn p
      constructor
      · intro h hf
        have hz := congrArg Fin.val (h (⟨0, by omega⟩ : Fin (j + 1)))
        change (p.val ⟨0, hn⟩).val = j at hz
        exact (Nat.ne_of_gt hj) (hz.symm.trans hf)
      · intro h x
        have h0 := (first_fixed_or_jump p hn).resolve_left h
        apply Fin.ext
        change (p.val ⟨x.val, by omega⟩).val = if x.val = 0 then j else x.val - 1
        split
        · next hx => simpa only [hx] using h0
        · next hx =>
          have hstep := first_cycle p hn h0 (x.val - 1) (by have := x.isLt; omega)
          have he : (⟨x.val - 1 + 1, by have := x.isLt; omega⟩ : Fin n) =
              ⟨x.val, by have := x.isLt; omega⟩ := Fin.ext (show x.val - 1 + 1 = x.val by omega)
          simpa only [he] using hstep

private theorem card_linePerm (j n : ℕ) (hj : 1 ≤ j) :
    Nat.card (LinePerm j n) = fibonacciP j (n + 1) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst n
      have : Unique (LinePerm j 0) :=
        ⟨⟨identityLine j 0⟩, fun p => Subtype.ext (Equiv.ext fun x => Fin.elim0 x)⟩
      rw [Nat.card_unique, fibonacciP_eq_one j 1 le_rfl hj]
    · have hn' : 0 < n := by omega
      have hfixed := Nat.card_congr (fixedEquiv j n hn')
      by_cases hjn : j < n
      · calc
          Nat.card (LinePerm j n) =
              Nat.card (LinePerm j (n - 1) ⊕ LinePerm j (n - (j + 1))) :=
            Nat.card_congr (((fixedEquiv j n hn').sumCongr (jumpEquiv hj hjn)).trans
              (Equiv.sumCompl (FixesFirst hn'))).symm
          _ = fibonacciP j (n + 1) := by
            rw [Nat.card_sum, ih (n - 1) (by omega), ih (n - (j + 1)) (by omega),
              fibonacciP_rec j (n + 1) (by omega)]
            congr 2 <;> omega
      · have hfix (p : LinePerm j n) : FixesFirst hn' p := by
          rcases first_fixed_or_jump p hn' with h | h
          · exact h
          · have := (p.val ⟨0, hn'⟩).isLt
            omega
        rw [← Nat.card_congr (Equiv.subtypeUnivEquiv hfix), ← hfixed,
          ih (n - 1) (by omega), show n - 1 + 1 = n by omega]
        by_cases he : n = j
        · subst n
          rw [fibonacciP_rec j (j + 1) (by omega)]
          simp
        · rw [fibonacciP_eq_one j n hn' (by omega),
            fibonacciP_eq_one j (n + 1) (by omega) (by omega)]

private def residueSize {m : ℕ} (i r : ℕ) (a : Fin m) := i + if a.val < r then 1 else 0

private theorem residue_bound {m i r q a : ℕ} (hr : r < m) (ha : a < m) :
    q * m + a < i * m + r ↔ q < residueSize i r (⟨a, ha⟩ : Fin m) := by
  change _ ↔ q < i + if a < r then 1 else 0
  rcases lt_trichotomy q i with h | rfl | h
  · have hm := Nat.mul_le_mul_right m (show q + 1 ≤ i by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    split <;> omega
  · split <;> omega
  · have hm := Nat.mul_le_mul_right m (show i + 1 ≤ q by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    split <;> omega

private theorem quotient_residue_inj {m x y a b : ℕ} (hm : 0 < m) (ha : a < m) (hb : b < m)
    (h : x * m + a = y * m + b) : x = y ∧ a = b := by
  have hab : a = b := by
    simpa only [Nat.mul_add_mod_of_lt ha, Nat.mul_add_mod_of_lt hb] using
      congrArg (fun z => z % m) h
  refine ⟨?_, hab⟩
  subst b
  have hmul : x * m = y * m := Nat.add_right_cancel h
  exact Nat.eq_of_mul_eq_mul_right hm hmul

private noncomputable def residueEquiv {m i r : ℕ} (hr : r < m) :
    (Σ a : Fin m, Fin (residueSize i r a)) ≃ Fin (i * m + r) := by
  let f : (Σ a : Fin m, Fin (residueSize i r a)) → Fin (i * m + r) :=
    fun ⟨a, q⟩ => ⟨q.val * m + a.val, (residue_bound hr a.isLt).mpr q.isLt⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ h
    have ⟨hxy, hab⟩ := quotient_residue_inj (by omega) a.isLt b.isLt (congrArg Fin.val h)
    obtain rfl : a = b := Fin.ext hab
    obtain rfl : x = y := Fin.ext hxy
    rfl
  · intro z
    have hm : 0 < m := by omega
    have ha := Nat.mod_lt z.val hm
    have hz := Nat.div_add_mod' z.val m
    have hq : z.val / m < residueSize i r (⟨z.val % m, ha⟩ : Fin m) :=
      (residue_bound hr ha).mp (by rw [hz]; exact z.isLt)
    exact ⟨⟨⟨z.val % m, ha⟩, ⟨z.val / m, hq⟩⟩, Fin.ext hz⟩

private theorem residueEquiv_val {m i r : ℕ} (hr : r < m) (a : Fin m)
    (x : Fin (residueSize i r a)) : (residueEquiv hr ⟨a, x⟩).val = x.val * m + a.val := rfl

private def Allowed (m j x y : ℕ) : Prop :=
  (y : ℤ) - (x : ℤ) ∈ ({-(m : ℤ), 0, ((j * m : ℕ) : ℤ)} : Finset ℤ)

private theorem allowed_mul_add_iff {m j a b x y : ℕ} (hm : 0 < m) (ha : a < m) (hb : b < m) :
    Allowed m j (x * m + a) (y * m + b) ↔ a = b ∧ LineStep j x y := by
  have hcases : Allowed m j (x * m + a) (y * m + b) ↔
      (y + 1) * m + b = x * m + a ∨ y * m + b = x * m + a ∨
        y * m + b = (x + j) * m + a := by
    simp only [Allowed, Finset.mem_insert, Finset.mem_singleton, Nat.add_mul, Nat.one_mul]
    push_cast
    omega
  rw [hcases]
  constructor
  · rintro (h | h | h)
    · obtain ⟨hy, hab⟩ := quotient_residue_inj hm hb ha h
      exact ⟨hab.symm, Or.inl hy⟩
    · obtain ⟨hy, hab⟩ := quotient_residue_inj hm hb ha h
      exact ⟨hab.symm, Or.inr (Or.inl hy)⟩
    · obtain ⟨hy, hab⟩ := quotient_residue_inj hm hb ha h
      exact ⟨hab.symm, Or.inr (Or.inr hy)⟩
  · rintro ⟨rfl, h | h | h⟩
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr (by rw [h]))

private def FiberStep {m i r : ℕ} (j : ℕ) :
    (Σ a : Fin m, Fin (residueSize i r a)) → (Σ a : Fin m, Fin (residueSize i r a)) → Prop
  | ⟨a, x⟩, y => ∃ z : Fin (residueSize i r a), y = ⟨a, z⟩ ∧ LineStep j x z

private theorem fiberStep_iff {m i r j : ℕ} (hr : r < m)
    (x y : Σ a : Fin m, Fin (residueSize i r a)) :
    Allowed m j (residueEquiv hr x) (residueEquiv hr y) ↔ FiberStep j x y := by
  obtain ⟨a, x⟩ := x
  obtain ⟨b, y⟩ := y
  rw [residueEquiv_val, residueEquiv_val, allowed_mul_add_iff (by omega) a.isLt b.isLt]
  constructor
  · rintro ⟨h, hstep⟩
    obtain rfl : a = b := Fin.ext h
    exact ⟨y, rfl, hstep⟩
  · intro h
    change ∃ z : Fin (residueSize i r a),
      (⟨b, y⟩ : Σ u : Fin m, Fin (residueSize i r u)) = ⟨a, z⟩ ∧ LineStep j x z at h
    obtain ⟨z, hz, hstep⟩ := h
    cases hz
    exact ⟨rfl, hstep⟩

private noncomputable def fiberPermEquiv (m i r j : ℕ) :
    (∀ a : Fin m, LinePerm j (residueSize i r a)) ≃
      {p : Equiv.Perm (Σ a : Fin m, Fin (residueSize i r a)) // ∀ x, FiberStep j x (p x)} := by
  let f (p : ∀ a : Fin m, LinePerm j (residueSize i r a)) :
      {p : Equiv.Perm (Σ a : Fin m, Fin (residueSize i r a)) // ∀ x, FiberStep j x (p x)} :=
    ⟨Equiv.sigmaCongrRight fun a => (p a).val, fun ⟨a, x⟩ =>
      ⟨(p a).val x, rfl, (p a).property x⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hpq
    funext a
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have h := congrArg (fun z => z.val ⟨a, x⟩) hpq
    exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
  · intro p
    let localFun (a : Fin m) (x : Fin (residueSize i r a)) := (p.property ⟨a, x⟩).choose
    have hlocal (a : Fin m) (x : Fin (residueSize i r a)) :
        p.val ⟨a, x⟩ = ⟨a, localFun a x⟩ ∧ LineStep j x (localFun a x) :=
      (p.property ⟨a, x⟩).choose_spec
    have hinj (a : Fin m) : Function.Injective (localFun a) := by
      intro x y hxy
      have h : p.val ⟨a, x⟩ = p.val ⟨a, y⟩ := by rw [(hlocal a x).1, (hlocal a y).1, hxy]
      exact Sigma.mk.inj_iff.mp (p.val.injective h) |>.2 |> eq_of_heq
    let g (a : Fin m) : LinePerm j (residueSize i r a) :=
      ⟨Equiv.ofBijective (localFun a) ⟨hinj a, Finite.surjective_of_injective (hinj a)⟩,
        fun x => (hlocal a x).2⟩
    refine ⟨g, Subtype.ext (Equiv.ext ?_)⟩
    rintro ⟨a, x⟩
    exact (hlocal a x).1.symm

private noncomputable def multiplePermEquiv (m i r j : ℕ) (hr : r < m) :
    (∀ a : Fin m, LinePerm j (residueSize i r a)) ≃
      {p : Equiv.Perm (Fin (i * m + r)) // ∀ x : Fin (i * m + r), Allowed m j x (p x)} :=
  (fiberPermEquiv m i r j).trans <|
    Equiv.subtypeEquiv (residueEquiv hr).permCongr fun p => by
      constructor
      · intro hp x
        obtain ⟨x, rfl⟩ := (residueEquiv hr).surjective x
        simpa using (fiberStep_iff hr x (p x)).mpr (hp x)
      · intro hp x
        apply (fiberStep_iff hr x (p x)).mp
        simpa using hp (residueEquiv hr x)

private theorem prod_residueSize {R : Type*} [CommMonoid R] {m i r : ℕ} (hr : r < m)
    (f : ℕ → R) : (∏ a : Fin m, f (residueSize i r a)) = f i ^ (m - r) * f (i + 1) ^ r := by
  let e := splitLine (show r + (m - r) = m by omega)
  rw [← e.prod_comp, Fintype.prod_sum_type]
  have hleft (a : Fin r) : residueSize i r (e (.inl a)) = i + 1 := by
    simp [residueSize, e, a.isLt]
  have hright (a : Fin (m - r)) : residueSize i r (e (.inr a)) = i := by
    simp [residueSize, e]
  simp only [hleft, hright, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- **Counting strongly restricted permutations with displacements $-m$, $0$, $jm$.** Let
$m, j, i, r$ be natural numbers with $j \ge 1$ and $r < m$, and let $F_j$ be the Fibonacci
$j$-numbers: $F_j(0) = 0$, $F_j(n) = 1$ for $1 \le n \le j$, and
$F_j(n) = F_j(n-1) + F_j(n-j-1)$ for $n > j$. Then the number of permutations $\pi$ of
$\{0, 1, \dots, im + r - 1\}$ such that $\pi(x) - x \in \{-m, 0, jm\}$ for every $x$ equals
$F_j(i+1)^{m-r} \, F_j(i+2)^r$.

In the paper's notation this is
$P^{\{-m,0,jm\}}_{im+r} = (f^{(j+1)}_i)^{m-r} (f^{(j+1)}_{i+1})^r$, where the
$(1,t)$-bonacci numbers $f^{(t)}_n$ satisfy $f^{(j+1)}_n = F_j(n+1)$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Corollary 14. -/
public theorem card_strongPerms_multiples_eq_fibonacciP
    (m j i r : ℕ) (hj : 1 ≤ j) (hr : r < m) :
    Nat.card {π : Equiv.Perm (Fin (i * m + r)) //
        ∀ x, ((π x : ℕ) : ℤ) - (x : ℕ) ∈ ({-(m : ℤ), 0, ((j * m : ℕ) : ℤ)} : Finset ℤ)} =
      fibonacciP j (i + 1) ^ (m - r) * fibonacciP j (i + 2) ^ r := by
  classical
  change Nat.card {p : Equiv.Perm (Fin (i * m + r)) //
      ∀ x : Fin (i * m + r), Allowed m j x (p x)} = _
  rw [← Nat.card_congr (multiplePermEquiv m i r j hr), Nat.card_pi]
  simp only [card_linePerm _ _ hj]
  exact prod_residueSize hr (fun n => fibonacciP j (n + 1))

/-- **The $(1,t)$-bonacci polynomials.** Fix a natural number $s$ and put $t = s + 1$. The
$(1,t)$-bonacci polynomials $f^{(t)}_n(x)$, $n \ge 0$, are the polynomials with natural-number
coefficients defined by $f^{(t)}_0(x) = 1$ and, for every $n \ge 0$,
$f^{(t)}_{n+1}(x) = f^{(t)}_n(x) + x \, f^{(t)}_{n-s}(x)$ if $s \le n$ and
$f^{(t)}_{n+1}(x) = f^{(t)}_n(x)$ if $n < s$.

Equivalently, $f^{(t)}_n(x) = f^{(t)}_{n-1}(x) + x \, f^{(t)}_{n-t}(x) + \delta_{n,0}$ with
$f^{(t)}_n(x) = 0$ for $n < 0$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 3.2. -/
@[expose] public noncomputable def oneTBonacciPolynomial (s : ℕ) : ℕ → Polynomial ℕ
  | 0 => 1
  | n + 1 =>
    oneTBonacciPolynomial s n +
      Polynomial.X * (if s ≤ n then oneTBonacciPolynomial s (n - s) else 0)
termination_by n => n
decreasing_by all_goals omega

/-- **Initial value of the $(1,t)$-bonacci polynomials.** For every natural number $s$, the
$(1,s+1)$-bonacci polynomial of index $0$ is $f^{(s+1)}_0(x) = 1$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 3.2. -/
public theorem oneTBonacciPolynomial_zero (s : ℕ) : oneTBonacciPolynomial s 0 = 1 := by
  rw [oneTBonacciPolynomial]

/-- **Recurrence for the $(1,t)$-bonacci polynomials.** For all natural numbers $s$ and $n$ with
$s \le n$, the $(1,s+1)$-bonacci polynomials $f^{(s+1)}_m(x)$, $m \ge 0$, satisfy
$f^{(s+1)}_{n+1}(x) = f^{(s+1)}_n(x) + x \, f^{(s+1)}_{n-s}(x)$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 3.2. -/
public theorem oneTBonacciPolynomial_succ_of_le (s n : ℕ) (h : s ≤ n) :
    oneTBonacciPolynomial s (n + 1) =
      oneTBonacciPolynomial s n + Polynomial.X * oneTBonacciPolynomial s (n - s) := by
  rw [oneTBonacciPolynomial]
  simp [h]

/-- **The $(1,t)$-bonacci polynomials below the recurrence range.** For all natural numbers $s$
and $n$ with $n < s$, the $(1,s+1)$-bonacci polynomials $f^{(s+1)}_m(x)$, $m \ge 0$, satisfy
$f^{(s+1)}_{n+1}(x) = f^{(s+1)}_n(x)$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 3.2. -/
public theorem oneTBonacciPolynomial_succ_of_lt (s n : ℕ) (h : n < s) :
    oneTBonacciPolynomial s (n + 1) = oneTBonacciPolynomial s n := by
  rw [oneTBonacciPolynomial]
  simp [show ¬ s ≤ n by omega]

private theorem excedanceCount_appendLine {j k l n : ℕ} (h : k + l = n)
    (p : LinePerm j k) (q : LinePerm j l) :
    excedanceCount n (appendLine h p q).val.val =
      excedanceCount k p.val + excedanceCount l q.val := by
  rw [excedanceCount_eq_sum, excedanceCount_eq_sum, excedanceCount_eq_sum]
  change (∑ x : Fin n, if x < (splitLine h).permCongr (Equiv.sumCongr p.val q.val) x
    then 1 else 0) = _
  rw [← (splitLine h).sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Sum.map_inr, Fin.lt_def, splitLine_left_val, splitLine_right_val, Nat.add_lt_add_iff_left]

private theorem excedanceCount_cycleLine {j : ℕ} (hj : 1 ≤ j) :
    excedanceCount (j + 1) (cycleLine j).val = 1 := by
  rw [excedanceCount_eq_sum]
  have h (x : Fin (j + 1)) : x < (cycleLine j).val x ↔ x = 0 := by
    rw [Fin.lt_def, ← Fin.val_eq_zero_iff]
    change x.val < (if x.val = 0 then j else x.val - 1) ↔ x.val = 0
    split <;> omega
  simp [h]

open scoped Classical in
private noncomputable def lineExcedancePolynomial (j n : ℕ) : Polynomial ℕ :=
  ∑ p : LinePerm j n, Polynomial.X ^ excedanceCount n p.val

private theorem lineExcedancePolynomial_eq (j n : ℕ) (hj : 1 ≤ j) :
    lineExcedancePolynomial j n = oneTBonacciPolynomial j n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      let : Unique (LinePerm j 0) :=
        ⟨⟨identityLine j 0⟩, fun p => Subtype.ext (Equiv.ext fun x => Fin.elim0 x)⟩
      simp [lineExcedancePolynomial, excedanceCount_eq_sum, oneTBonacciPolynomial_zero]
    | succ n =>
      let fixed := fixedEquiv j (n + 1) (Nat.succ_pos n)
      have hfixed (p : LinePerm j n) :
          excedanceCount (n + 1) (fixed p).val.val = excedanceCount n p.val := by
        change excedanceCount (n + 1) (appendLine _ (identityLine j 1) p).val.val = _
        rw [excedanceCount_appendLine]
        simp [excedanceCount_eq_sum, identityLine]
      by_cases h : j ≤ n
      · let t := n + 1 - (j + 1)
        let jump := jumpEquiv hj (Nat.lt_succ_of_le h)
        let e := (fixed.sumCongr jump).trans (Equiv.sumCompl (FixesFirst (Nat.succ_pos n)))
        have hjump (p : LinePerm j t) :
            excedanceCount (n + 1) (jump p).val.val = 1 + excedanceCount t p.val := by
          change excedanceCount (n + 1) (appendLine _ (cycleLine j) p).val.val = _
          rw [excedanceCount_appendLine, excedanceCount_cycleLine hj]
        rw [lineExcedancePolynomial, ← e.sum_comp, Fintype.sum_sum_type]
        change (∑ p : LinePerm j n,
          (Polynomial.X : Polynomial ℕ) ^ excedanceCount (n + 1) (fixed p).val.val) +
          (∑ p : LinePerm j t, Polynomial.X ^ excedanceCount (n + 1) (jump p).val.val) = _
        simp only [hfixed, hjump, pow_add, pow_one, ← Finset.mul_sum]
        change lineExcedancePolynomial j n + Polynomial.X * lineExcedancePolynomial j t = _
        rw [ih n (by omega), ih t (by dsimp [t]; omega),
          oneTBonacciPolynomial_succ_of_le j n h, show t = n - j from Nat.succ_sub_succ_eq_sub n j]
      · have hall (p : LinePerm j (n + 1)) : FixesFirst (Nat.succ_pos n) p := by
          rcases first_fixed_or_jump p (Nat.succ_pos n) with h₀ | h₀
          · exact h₀
          · have := (p.val ⟨0, Nat.succ_pos n⟩).isLt
            omega
        let e := fixed.trans (Equiv.subtypeUnivEquiv hall)
        rw [lineExcedancePolynomial, ← e.sum_comp]
        change (∑ p : LinePerm j n,
          (Polynomial.X : Polynomial ℕ) ^ excedanceCount (n + 1) (fixed p).val.val) = _
        simp only [hfixed]
        exact (ih n (by omega)).trans (oneTBonacciPolynomial_succ_of_lt j n (by omega)).symm

private theorem excedanceCount_multiplePermEquiv {m j i r : ℕ} (hr : r < m)
    (p : ∀ a : Fin m, LinePerm j (residueSize i r a)) :
    excedanceCount (i * m + r) (multiplePermEquiv m i r j hr p).val =
      ∑ a : Fin m, excedanceCount (residueSize i r a) (p a).val := by
  rw [excedanceCount_eq_sum, ← (residueEquiv hr).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [excedanceCount_eq_sum]
  apply Finset.sum_congr rfl
  intro x _
  let e := residueEquiv (i := i) hr
  change (if e ⟨a, x⟩ < e.permCongr (Equiv.sigmaCongrRight fun b => (p b).val) (e ⟨a, x⟩)
    then 1 else 0) = _
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply,
    Fin.lt_def, e, residueEquiv_val, Nat.add_lt_add_iff_right,
    Nat.mul_lt_mul_right (Nat.zero_lt_of_lt hr)]

open scoped Classical in
private theorem sum_excedanceWeights (m j i r : ℕ) (hj : 1 ≤ j) (hr : r < m) :
    (∑ p : {p : Equiv.Perm (Fin (i * m + r)) // ∀ x : Fin (i * m + r), Allowed m j x (p x)},
      (Polynomial.X : Polynomial ℕ) ^ excedanceCount (i * m + r) p.val) =
      oneTBonacciPolynomial j i ^ (m - r) * oneTBonacciPolynomial j (i + 1) ^ r := by
  classical
  rw [← (multiplePermEquiv m i r j hr).sum_comp]
  simp only [excedanceCount_multiplePermEquiv hr, ← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (a : Fin m) (p : LinePerm j (residueSize i r a)) =>
    (Polynomial.X : Polynomial ℕ) ^ excedanceCount (residueSize i r a) p.val)]
  change (∏ a : Fin m, lineExcedancePolynomial j (residueSize i r a)) = _
  simp only [lineExcedancePolynomial_eq _ _ hj, prod_residueSize hr]

/-- **Excedances of strongly restricted permutations with displacements $-m$, $0$, $jm$.** Let
$m, j, i, r, k$ be natural numbers with $j \ge 1$ and $r < m$, and let $f_n(x)$ be the
$(1, j+1)$-bonacci polynomials with natural-number coefficients: $f_0(x) = 1$, and
$f_{n+1}(x) = f_n(x) + x f_{n-j}(x)$ if $n \ge j$, $f_{n+1}(x) = f_n(x)$ if $n < j$. Then the
number of permutations $\pi$ of $\{0, 1, \dots, im + r - 1\}$ with $\pi(a) - a \in \{-m, 0, jm\}$
for every $a$ and with exactly $k$ excedances (points $a$ with $\pi(a) > a$) equals the
coefficient of $x^k$ in $f_i(x)^{m-r} f_{i+1}(x)^r$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Corollary 14. -/
public theorem card_strongPerms_multiples_excedance_eq_coeff
    (m j i r k : ℕ) (hj : 1 ≤ j) (hr : r < m) :
    Nat.card {π : Equiv.Perm (Fin (i * m + r)) //
        (∀ x, ((π x : ℕ) : ℤ) - (x : ℕ) ∈ ({-(m : ℤ), 0, ((j * m : ℕ) : ℤ)} : Finset ℤ)) ∧
        excedanceCount (i * m + r) π = k} =
      ((oneTBonacciPolynomial j i) ^ (m - r) * (oneTBonacciPolynomial j (i + 1)) ^ r).coeff k := by
  classical
  let P := {p : Equiv.Perm (Fin (i * m + r)) // ∀ x : Fin (i * m + r), Allowed m j x (p x)}
  let count (p : P) := excedanceCount (i * m + r) p.val
  let e : {p : P // count p = k} ≃
      {p : Equiv.Perm (Fin (i * m + r)) // (∀ x : Fin (i * m + r), Allowed m j x (p x)) ∧
        excedanceCount (i * m + r) p = k} :=
    Equiv.subtypeSubtypeEquivSubtypeInter
      (fun (p : Equiv.Perm (Fin (i * m + r))) => ∀ x : Fin (i * m + r), Allowed m j x (p x))
      (fun p => excedanceCount (i * m + r) p = k)
  change Nat.card {p : Equiv.Perm (Fin (i * m + r)) //
    (∀ x : Fin (i * m + r), Allowed m j x (p x)) ∧ excedanceCount (i * m + r) p = k} = _
  rw [← Nat.card_congr e, ← sum_excedanceWeights m j i r hj hr, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  congr 1
  exact Finset.filter_congr fun _ _ => eq_comm



private def upStarts {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.univ.filter fun x : Fin n => x < p x).map ⟨Fin.val, Fin.val_injective⟩

private theorem mem_upStarts {n : ℕ} (p : Equiv.Perm (Fin n)) (a : ℕ) :
    a ∈ upStarts p ↔ ∃ ha : a < n, a < (p ⟨a, ha⟩).val := by
  rw [upStarts, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.isLt, (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨ha, hx⟩
    exact ⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

private theorem card_upStarts {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (upStarts p).card = excedanceCount n p := by
  rw [upStarts, Finset.card_map, excedanceCount_eq_sum, Finset.sum_boole]
  rfl

private theorem appendLine_lt_left {j k l n : ℕ} (h : k + l = n)
    (p : LinePerm j k) (q : LinePerm j l) (x : Fin k) :
    splitLine h (.inl x) < (appendLine h p q).val.val (splitLine h (.inl x)) ↔ x < p.val x := by
  change splitLine h (.inl x) <
    (splitLine h).permCongr (Equiv.sumCongr p.val q.val) (splitLine h (.inl x)) ↔ _
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Fin.lt_def, splitLine_left_val]

private theorem appendLine_lt_right {j k l n : ℕ} (h : k + l = n)
    (p : LinePerm j k) (q : LinePerm j l) (x : Fin l) :
    splitLine h (.inr x) < (appendLine h p q).val.val (splitLine h (.inr x)) ↔ x < q.val x := by
  change splitLine h (.inr x) <
    (splitLine h).permCongr (Equiv.sumCongr p.val q.val) (splitLine h (.inr x)) ↔ _
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inr, Fin.lt_def, splitLine_right_val, Nat.add_lt_add_iff_left]

private theorem upStarts_appendLine {j k l n : ℕ} (h : k + l = n)
    (p : LinePerm j k) (q : LinePerm j l) :
    upStarts (appendLine h p q).val.val =
      upStarts p.val ∪ (upStarts q.val).image (k + ·) := by
  classical
  ext a
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · intro ha
    obtain ⟨hn, ha⟩ := (mem_upStarts _ a).mp ha
    obtain ⟨x | x, hx⟩ := (splitLine h).surjective (⟨a, hn⟩ : Fin n)
    · have hv : x.val = a := by simpa only [splitLine_left_val] using congrArg Fin.val hx
      have ha' : (⟨a, hn⟩ : Fin n) < (appendLine h p q).val.val ⟨a, hn⟩ := ha
      rw [← hx] at ha'
      have hx' : x.val ∈ upStarts p.val :=
        (mem_upStarts _ _).mpr ⟨x.isLt, (appendLine_lt_left h p q x).mp ha'⟩
      exact Or.inl (hv ▸ hx')
    · have hv := congrArg Fin.val hx
      rw [splitLine_right_val] at hv
      have ha' : (⟨a, hn⟩ : Fin n) < (appendLine h p q).val.val ⟨a, hn⟩ := ha
      rw [← hx] at ha'
      refine Or.inr ⟨x.val, (mem_upStarts _ _).mpr ?_, hv⟩
      exact ⟨x.isLt, (appendLine_lt_right h p q x).mp ha'⟩
  · rintro (ha | ⟨b, hb, rfl⟩)
    · obtain ⟨hk, hp⟩ := (mem_upStarts _ a).mp ha
      let x := splitLine h (.inl (⟨a, hk⟩ : Fin k))
      have hx : x.val = a := splitLine_left_val h _
      have hx' : x ∈ (Finset.univ.filter fun x : Fin n => x < (appendLine h p q).val.val x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (appendLine_lt_left h p q _).mpr hp⟩
      exact Finset.mem_map.mpr ⟨x, hx', hx⟩
    · obtain ⟨hl, hq⟩ := (mem_upStarts _ b).mp hb
      let x := splitLine h (.inr (⟨b, hl⟩ : Fin l))
      have hx : x.val = k + b := splitLine_right_val h _
      have hx' : x ∈ (Finset.univ.filter fun x : Fin n => x < (appendLine h p q).val.val x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (appendLine_lt_right h p q _).mpr hq⟩
      exact Finset.mem_map.mpr ⟨x, hx', hx⟩


private def StartsFit (j n : ℕ) (s : Finset ℕ) : Prop :=
  (∀ x ∈ s, x + j < n) ∧ ∀ x ∈ s, ∀ y ∈ s, x < y → x + j < y

private theorem startsFit_image_add_iff (j a n : ℕ) (s : Finset ℕ) :
    StartsFit j (a + n) (s.image (a + ·)) ↔ StartsFit j n s := by
  constructor
  · intro ⟨hb, hs⟩
    constructor
    · intro x hx
      have h := hb (a + x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      omega
    · intro x hx y hy hxy
      have h := hs (a + x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        (a + y) (Finset.mem_image.mpr ⟨y, hy, rfl⟩) (by omega)
      omega
  · intro ⟨hb, hs⟩
    constructor
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have h := hb u hu
      omega
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have h := hs u hu v hv (by omega)
      omega

private theorem startsFit_insert_zero_iff {j n : ℕ} (hj : j < n) {s : Finset ℕ}
    (hs : ∀ x ∈ s, j < x) : StartsFit j n (insert 0 s) ↔ StartsFit j n s := by
  constructor
  · intro ⟨hb, hd⟩
    exact ⟨fun x hx => hb x (Finset.mem_insert_of_mem hx),
      fun x hx y hy => hd x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)⟩
  · intro ⟨hb, hd⟩
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simpa using hj
      · exact hb x hx
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · omega
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simpa using hs y hy
      · exact hd x hx y hy hxy

private theorem image_add_sub {a : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, a ≤ x) :
    (s.image (· - a)).image (a + ·) = s := by
  rw [Finset.image_image]
  calc
    _ = s.image id := by
      apply Finset.image_congr
      intro x hx
      have h := hs x hx
      change a + (x - a) = x
      omega
    _ = s := Finset.image_id

private theorem forall_lt_mem_image_add (a : ℕ) (s : Finset ℕ) :
    ∀ x ∈ s.image (a + 1 + ·), a < x := by
  intro x hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
  omega

private theorem upStarts_identityLine (j n : ℕ) : upStarts (identityLine j n).val = ∅ := by
  ext a
  simp [mem_upStarts, identityLine]

private theorem upStarts_cycleLine {j : ℕ} (hj : 1 ≤ j) :
    upStarts (cycleLine j).val = {0} := by
  ext a
  rw [mem_upStarts, Finset.mem_singleton]
  constructor
  · rintro ⟨ha, hu⟩
    change a < (if a = 0 then j else a - 1) at hu
    split at hu <;> omega
  · rintro rfl
    refine ⟨by omega, ?_⟩
    change 0 < j
    omega

private theorem upStarts_fixedEquiv (j n : ℕ) (hn : 0 < n) (p : LinePerm j (n - 1)) :
    upStarts ((fixedEquiv j n hn p).val.val) = (upStarts p.val).image (1 + ·) := by
  change upStarts (appendLine (show 1 + (n - 1) = n by omega) (identityLine j 1) p).val.val = _
  rw [upStarts_appendLine, upStarts_identityLine, Finset.empty_union]

private theorem upStarts_jumpEquiv {j n : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    (p : LinePerm j (n - (j + 1))) :
    upStarts ((jumpEquiv hj hjn p).val.val) = insert 0 ((upStarts p.val).image (j + 1 + ·)) := by
  change upStarts (appendLine (show j + 1 + (n - (j + 1)) = n by omega) (cycleLine j) p).val.val = _
  rw [upStarts_appendLine, upStarts_cycleLine hj, Finset.singleton_union]

private theorem zero_mem_upStarts_iff {j n : ℕ} (hn : 0 < n) (p : LinePerm j n) :
    0 ∈ upStarts p.val ↔ ¬ FixesFirst hn p := by
  rw [mem_upStarts]
  constructor
  · rintro ⟨_, h⟩
    simp only [FixesFirst]
    omega
  · intro h
    simp only [FixesFirst] at h
    exact ⟨hn, Nat.pos_of_ne_zero h⟩


private theorem startsFit_of_subset {j n : ℕ} {s t : Finset ℕ}
    (h : s ⊆ t) (ht : StartsFit j n t) : StartsFit j n s :=
  ⟨fun a ha => ht.1 a (h ha), fun a ha b hb => ht.2 a (h ha) b (h hb)⟩

private theorem lineStarts_spec (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    (∀ p : LinePerm j n, StartsFit j n (upStarts p.val)) ∧
    (∀ s : Finset ℕ, StartsFit j n s → ∃! p : LinePerm j n, upStarts p.val = s) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 0 < n
    · have fixedLen : 1 + (n - 1) = n := by omega
      have jumpLen (hjn : j < n) : j + 1 + (n - (j + 1)) = n := by omega
      have jump_lt (p : LinePerm j n) (hf : ¬ FixesFirst hn p) : j < n := by
        have hh := (first_fixed_or_jump p hn).resolve_left hf
        have hlt := (p.val ⟨0, hn⟩).isLt
        rwa [hh] at hlt
      constructor
      · intro p
        by_cases hf : FixesFirst hn p
        · let e := fixedEquiv j n hn
          let q := e.symm ⟨p, hf⟩
          have hq : (e q).val = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hf⟩)
          rw [← hq, upStarts_fixedEquiv]
          have h := (startsFit_image_add_iff j 1 (n - 1) _).mpr ((ih _ (by omega)).1 q)
          simpa only [fixedLen] using h
        · have hjn := jump_lt p hf
          let e := jumpEquiv hj hjn
          let q := e.symm ⟨p, hf⟩
          have hq : (e q).val = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hf⟩)
          rw [← hq, upStarts_jumpEquiv hj hjn]
          apply (startsFit_insert_zero_iff hjn (forall_lt_mem_image_add j _)).mpr
          have h := (startsFit_image_add_iff j (j + 1) (n - (j + 1)) _).mpr
            ((ih _ (by omega)).1 q)
          simpa only [jumpLen hjn] using h
      · intro s hs
        by_cases h0 : 0 ∈ s
        · have hjn : j < n := by simpa only [Nat.zero_add] using hs.1 0 h0
          let t := (s.erase 0).image (· - (j + 1))
          have hgt : ∀ x ∈ s.erase 0, j < x := by
            intro x hx
            obtain ⟨hx0, hx⟩ := Finset.mem_erase.mp hx
            simpa only [Nat.zero_add] using hs.2 0 h0 x hx (Nat.pos_of_ne_zero hx0)
          have hshift : t.image (j + 1 + ·) = s.erase 0 :=
            image_add_sub (fun x hx => hgt x hx)
          have hfit : StartsFit j (n - (j + 1)) t := by
            apply (startsFit_image_add_iff j (j + 1) _ t).mp
            rw [jumpLen hjn, hshift]
            exact startsFit_of_subset (Finset.erase_subset _ _) hs
          obtain ⟨q, hq, huniq⟩ := (ih (n - (j + 1)) (by omega)).2 t hfit
          let e := jumpEquiv hj hjn
          refine ⟨(e q).val, ?_, ?_⟩
          · change upStarts ((jumpEquiv hj hjn q).val.val) = s
            rw [upStarts_jumpEquiv hj hjn, hq, hshift, Finset.insert_erase h0]
          · intro p hp
            have hf : ¬ FixesFirst hn p := (zero_mem_upStarts_iff hn p).mp (hp.symm ▸ h0)
            let z := e.symm ⟨p, hf⟩
            have hz : (e z).val = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hf⟩)
            have he : insert 0 ((upStarts z.val).image (j + 1 + ·)) = s := by
              rw [← upStarts_jumpEquiv hj hjn, hz, hp]
            have hnot : 0 ∉ (upStarts z.val).image (j + 1 + ·) := by
              intro h
              have := forall_lt_mem_image_add j (upStarts z.val) 0 h
              omega
            have hs' : (upStarts z.val).image (j + 1 + ·) = s.erase 0 := by
              simpa only [Finset.erase_insert hnot] using
                congrArg (fun u : Finset ℕ => u.erase 0) he
            have ht := Finset.image_injective (f := (j + 1 + ·))
              (fun _ _ h => Nat.add_left_cancel h) (hs'.trans hshift.symm)
            rw [← hz, huniq z ht]
        · let t := s.image (· - 1)
          have hshift : t.image (1 + ·) = s := image_add_sub fun x hx => by
            have : x ≠ 0 := fun h => h0 (h ▸ hx)
            omega
          have ht : StartsFit j (n - 1) t := by
            apply (startsFit_image_add_iff j 1 _ t).mp
            rw [fixedLen, hshift]
            exact hs
          obtain ⟨q, hq, huniq⟩ := (ih (n - 1) (by omega)).2 t ht
          let e := fixedEquiv j n hn
          refine ⟨(e q).val, ?_, ?_⟩
          · change upStarts ((fixedEquiv j n hn q).val.val) = s
            rw [upStarts_fixedEquiv j n hn, hq, hshift]
          · intro p hp
            have hf : FixesFirst hn p := by
              by_contra h
              have hmark := (zero_mem_upStarts_iff hn p).mpr h
              exact h0 (hp ▸ hmark)
            let z := e.symm ⟨p, hf⟩
            have hz : (e z).val = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hf⟩)
            have he : (upStarts z.val).image (1 + ·) = s := by
              rw [← upStarts_fixedEquiv j n hn z, hz, hp]
            have hzq := Finset.image_injective (f := ((1 : ℕ) + ·))
              (fun _ _ h => Nat.add_left_cancel h) (he.trans hshift.symm)
            rw [← hz, huniq z hzq]
    · obtain rfl : n = 0 := by omega
      have hp (p : LinePerm j 0) : upStarts p.val = ∅ := by
        ext a
        simp [mem_upStarts]
      constructor
      · intro p
        rw [hp]
        simp [StartsFit]
      · intro s hs
        have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          have h := hs.1 x hx
          omega
        refine ⟨identityLine j 0, (hp _).trans he.symm, fun p _ => ?_⟩
        exact Subtype.ext (Equiv.ext fun x => Fin.elim0 x)

private noncomputable def lineStartsEquiv (j n : ℕ) (hj : 1 ≤ j) :
    LinePerm j n ≃ {s : Finset ℕ // StartsFit j n s} := by
  let fit := lineStarts_spec j hj n
  let f (p : LinePerm j n) : {s : Finset ℕ // StartsFit j n s} :=
    ⟨upStarts p.val, fit.1 p⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q h
    have h' := congrArg Subtype.val h
    obtain ⟨r, hr, huniq⟩ := fit.2 (upStarts p.val) (fit.1 p)
    exact (huniq p rfl).trans (huniq q h'.symm).symm
  · intro s
    obtain ⟨p, hp, _⟩ := fit.2 s.val s.property
    exact ⟨p, Subtype.ext hp⟩

private theorem lineStartsEquiv_card (j n : ℕ) (hj : 1 ≤ j) (p : LinePerm j n) :
    ((lineStartsEquiv j n hj p).val).card = excedanceCount n p.val :=
  card_upStarts p.val


private def CombStarts (m j n : ℕ) (s : Finset ℕ) : Prop :=
  (∀ x ∈ s, x + j * m < n) ∧
    ∀ x ∈ s, ∀ y ∈ s, ∀ d ∈ Finset.Icc 1 j, y ≠ x + d * m

private def lineSlice (m a : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (s.filter fun x => x % m = a).image (· / m)

private theorem mem_lineSlice {m a : ℕ} (ha : a < m) (s : Finset ℕ) (x : ℕ) :
    x ∈ lineSlice m a s ↔ x * m + a ∈ s := by
  rw [lineSlice, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, hr⟩ := Finset.mem_filter.mp hy
    rwa [← hr, Nat.div_add_mod']
  · intro hx
    have hmod := Nat.mul_add_mod_of_lt (a := x) ha
    have hdiv := Nat.div_add_mod' (x * m + a) m
    rw [hmod] at hdiv
    obtain ⟨hdiv, _⟩ := quotient_residue_inj (Nat.zero_lt_of_lt ha) ha ha hdiv
    exact ⟨x * m + a, Finset.mem_filter.mpr ⟨hx, hmod⟩, hdiv⟩

private def glueStarts {m : ℕ} (s : Fin m → Finset ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun a => (s a).image (fun x => x * m + a.val)

private theorem mem_glueStarts {m : ℕ} (s : Fin m → Finset ℕ) (x : ℕ) :
    x ∈ glueStarts s ↔ ∃ a : Fin m, ∃ q ∈ s a, q * m + a.val = x := by
  simp only [glueStarts, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

private theorem lineSlice_glueStarts {m : ℕ} (s : Fin m → Finset ℕ) (a : Fin m) :
    lineSlice m a.val (glueStarts s) = s a := by
  ext q
  rw [mem_lineSlice a.isLt, mem_glueStarts]
  constructor
  · rintro ⟨b, x, hx, he⟩
    obtain ⟨hquot, hres⟩ := quotient_residue_inj (Nat.zero_lt_of_lt a.isLt) b.isLt a.isLt he
    obtain rfl : b = a := Fin.ext hres
    exact hquot ▸ hx
  · intro hq
    exact ⟨a, q, hq, rfl⟩

private theorem glueStarts_lineSlice {m : ℕ} (hm : 0 < m) (s : Finset ℕ) :
    glueStarts (fun a : Fin m => lineSlice m a.val s) = s := by
  ext x
  rw [mem_glueStarts]
  constructor
  · rintro ⟨a, q, hq, rfl⟩
    exact (mem_lineSlice a.isLt _ _).mp hq
  · intro hx
    let a : Fin m := ⟨x % m, Nat.mod_lt x hm⟩
    have he : x / m * m + a.val = x := Nat.div_add_mod' x m
    exact ⟨a, x / m, (mem_lineSlice a.isLt _ _).mpr (he.symm ▸ hx), he⟩

private theorem combStarts_iff_lineSlices {m i r : ℕ} (hr : r < m) (j : ℕ) (s : Finset ℕ) :
    CombStarts m j (i * m + r) s ↔
      ∀ a : Fin m, StartsFit j (residueSize i r a) (lineSlice m a.val s) := by
  have hm : 0 < m := Nat.zero_lt_of_lt hr
  constructor
  · rintro ⟨fit, unique⟩ a
    constructor
    · intro x hx
      apply (residue_bound hr a.isLt).mp
      have h := fit (x * m + a.val) ((mem_lineSlice a.isLt s x).mp hx)
      rw [Nat.add_mul]
      omega
    · intro x hx y hy hxy
      by_contra! h
      have hd : y - x ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr (by omega)
      have hu := unique (x * m + a.val) ((mem_lineSlice a.isLt s x).mp hx)
        (y * m + a.val) ((mem_lineSlice a.isLt s y).mp hy) (y - x) hd
      apply hu
      have hcut : x + (y - x) = y := by omega
      calc
        y * m + a.val = (x + (y - x)) * m + a.val :=
          congrArg (fun z => z * m + a.val) hcut.symm
        _ = x * m + a.val + (y - x) * m := by
          rw [Nat.add_mul]
          omega
  · intro fit
    constructor
    · intro x hx
      let a : Fin m := ⟨x % m, Nat.mod_lt x hm⟩
      have he : x / m * m + a.val = x := Nat.div_add_mod' x m
      have hs := (mem_lineSlice a.isLt s (x / m)).mpr (he.symm ▸ hx)
      have h := (residue_bound hr a.isLt).mpr ((fit a).1 _ hs)
      rw [Nat.add_mul] at h
      omega
    · intro x hx y hy d hd hxy
      let a : Fin m := ⟨x % m, Nat.mod_lt x hm⟩
      have he : x / m * m + a.val = x := Nat.div_add_mod' x m
      have hy' : (x / m + d) * m + a.val = y := by
        rw [Nat.add_mul]
        omega
      have hs := (mem_lineSlice a.isLt s (x / m)).mpr (he.symm ▸ hx)
      have ht := (mem_lineSlice a.isLt s (x / m + d)).mpr (hy'.symm ▸ hy)
      obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
      have bh := (fit a).2 _ hs _ ht (by omega)
      omega

private noncomputable def combStartsEquiv {m i r : ℕ} (hr : r < m) (j : ℕ) :
    (∀ a : Fin m, {s : Finset ℕ // StartsFit j (residueSize i r a) s}) ≃
      {s : Finset ℕ // CombStarts m j (i * m + r) s} where
  toFun s := ⟨glueStarts (fun a => (s a).val), (combStarts_iff_lineSlices hr j _).mpr fun a => by
    rw [lineSlice_glueStarts]
    exact (s a).property⟩
  invFun s a := ⟨lineSlice m a.val s.val, (combStarts_iff_lineSlices hr j s.val).mp s.property a⟩
  left_inv s := funext fun a => Subtype.ext (lineSlice_glueStarts (fun b => (s b).val) a)
  right_inv s := Subtype.ext (glueStarts_lineSlice (Nat.zero_lt_of_lt hr) s.val)


private theorem card_glueStarts {m : ℕ} (hm : 0 < m) (s : Fin m → Finset ℕ) :
    (glueStarts s).card = ∑ a : Fin m, (s a).card := by
  classical
  unfold glueStarts
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro a _
    exact Finset.card_image_of_injective _ fun _ _ h =>
      (quotient_residue_inj hm a.isLt a.isLt h).1
  · intro a _ b _ hab
    change Disjoint ((s a).image (fun x => x * m + a.val))
      ((s b).image (fun x => x * m + b.val))
    rw [Finset.disjoint_left]
    intro z ha hb
    obtain ⟨x, _, hxa⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, hyb⟩ := Finset.mem_image.mp hb
    exact hab (Fin.ext (quotient_residue_inj hm a.isLt b.isLt (hxa.trans hyb.symm)).2)

private noncomputable def allowedStartsEquiv (m j i r : ℕ) (hj : 1 ≤ j) (hr : r < m) :
    {p : Equiv.Perm (Fin (i * m + r)) // ∀ x : Fin (i * m + r), Allowed m j x (p x)} ≃
      {s : Finset ℕ // CombStarts m j (i * m + r) s} :=
  (multiplePermEquiv m i r j hr).symm.trans <|
    (Equiv.piCongrRight fun a : Fin m => lineStartsEquiv j (residueSize i r a) hj).trans
      (combStartsEquiv hr j)

private theorem allowedStartsEquiv_card (m j i r : ℕ) (hj : 1 ≤ j) (hr : r < m)
    (p : {p : Equiv.Perm (Fin (i * m + r)) // ∀ x : Fin (i * m + r), Allowed m j x (p x)}) :
    (allowedStartsEquiv m j i r hj hr p).val.card = excedanceCount (i * m + r) p.val := by
  let e := multiplePermEquiv m i r j hr
  obtain ⟨q, rfl⟩ := e.surjective p
  change (glueStarts fun a =>
    (lineStartsEquiv j (residueSize i r a) hj (e.symm (e q) a)).val).card =
      excedanceCount (i * m + r) (e q).val
  simp only [Equiv.symm_apply_apply, card_glueStarts (Nat.zero_lt_of_lt hr), lineStartsEquiv_card]
  exact (excedanceCount_multiplePermEquiv hr q).symm

private theorem card_combStarts_eq_card_allowed (m j i r k : ℕ) (hj : 1 ≤ j) (hr : r < m) :
    Nat.card {s : Finset ℕ // CombStarts m j (i * m + r) s ∧ s.card = k} =
      Nat.card {p : Equiv.Perm (Fin (i * m + r)) //
        (∀ x : Fin (i * m + r), Allowed m j x (p x)) ∧ excedanceCount (i * m + r) p = k} := by
  let P := {p : Equiv.Perm (Fin (i * m + r)) // ∀ x : Fin (i * m + r), Allowed m j x (p x)}
  let S := {s : Finset ℕ // CombStarts m j (i * m + r) s}
  let count (p : P) := excedanceCount (i * m + r) p.val
  let f : {p : P // count p = k} ≃ {s : S // s.val.card = k} :=
    Equiv.subtypeEquiv (allowedStartsEquiv m j i r hj hr) fun p => by
      rw [allowedStartsEquiv_card m j i r hj hr]
  let eS := Equiv.subtypeSubtypeEquivSubtypeInter
    (CombStarts m j (i * m + r)) (fun s => s.card = k)
  let eP := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : Equiv.Perm (Fin (i * m + r)) => ∀ x : Fin (i * m + r), Allowed m j x (p x))
    (fun p => excedanceCount (i * m + r) p = k)
  exact Nat.card_congr ((eS.symm.trans f.symm).trans eP)


private theorem sup_multiples (m j : ℕ) (hj : 1 ≤ j) :
    ((Finset.Icc 1 j).image fun d => d * m).sup id = j * m := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.mul_le_mul_right m (Finset.mem_Icc.mp hd).2
  · exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, le_rfl⟩, rfl⟩)

private theorem mem_multiplesTilings (m j n k : ℕ) (hm : 0 < m) (hj : 1 ≤ j) (s : Finset ℕ) :
    s ∈ restrictedOverlapTilings ((Finset.Icc 1 j).image fun d => d * m) n k ↔
      CombStarts m j n s ∧ s.card = k := by
  rw [restrictedOverlapTilings, Finset.mem_filter, Finset.mem_powersetCard, sup_multiples m j hj]
  constructor
  · rintro ⟨⟨hfit, hc⟩, hsep⟩
    refine ⟨⟨fun x hx => (Finset.mem_filter.mp (hfit hx)).2, ?_⟩, hc⟩
    intro x hx y hy d hd
    have hdpos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
    exact hsep y hy x hx (d * m) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
      (Nat.ne_of_gt (Nat.mul_pos hdpos hm))
  · rintro ⟨⟨hfit, hsep⟩, hc⟩
    refine ⟨⟨?_, hc⟩, ?_⟩
    · intro x hx
      have h := hfit x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
    · intro y hy x hx e he _
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      exact hsep x hx y hy d hd

private theorem card_multiplesTilings (m j n k : ℕ) (hm : 0 < m) (hj : 1 ≤ j) :
    restrictedOverlapTilingCount ((Finset.Icc 1 j).image fun d => d * m) n k =
      Nat.card {s : Finset ℕ // CombStarts m j n s ∧ s.card = k} := by
  let F := restrictedOverlapTilings ((Finset.Icc 1 j).image fun d => d * m) n k
  change F.card = _
  calc
    F.card = Nat.card ↥F := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = _ := Nat.card_congr (Equiv.subtypeEquivRight (mem_multiplesTilings m j n k hm hj))

/-- **Forbidden differences m, 2m, …, jm and strongly restricted permutations.** For natural
numbers $m \ge 1$, $j \ge 1$, $n$ and $k$, the number of $k$-subsets of $\{1, \dots, n\}$ in
which no two elements differ by an element of $\{m, 2m, \dots, jm\}$ equals the number of
permutations $\pi$ of $\{0, 1, \dots, n + jm - 1\}$ such that $\pi(i) - i \in \{-m, 0, jm\}$ for
every $i$ and $\pi$ has exactly $k$ excedances (points $i$ with $\pi(i) > i$).

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Theorem 13. -/
public theorem restrictedCombinationCount_multiples_eq_card_strongPerms
    (m j n k : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    restrictedCombinationCount ((Finset.Icc 1 j).image fun u => u * m) n k =
      Nat.card {π : Equiv.Perm (Fin (n + j * m)) //
        (∀ i, ((π i : ℕ) : ℤ) - (i : ℕ) ∈ ({-(m : ℤ), 0, ((j * m : ℕ) : ℤ)} : Finset ℤ)) ∧
        excedanceCount (n + j * m) π = k} := by
  have hm' : 0 < m := by omega
  rw [(restrictedCombinationCount_eq_restrictedOverlapTilingCount _ n k).1, sup_multiples m j hj,
    card_multiplesTilings m j _ k hm' hj]
  let N := n + j * m
  change Nat.card {s : Finset ℕ // CombStarts m j N s ∧ s.card = k} =
    Nat.card {p : Equiv.Perm (Fin N) // (∀ x : Fin N, Allowed m j x (p x)) ∧ excedanceCount N p = k}
  have h := card_combStarts_eq_card_allowed m j (N / m) (N % m) k hj (Nat.mod_lt N hm')
  rw [Nat.div_add_mod'] at h
  exact h

end MetaMathlibExt
