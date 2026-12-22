/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Sharp sum and product growth for five nonzero residues modulo 17 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def dom : Finset (ZMod 17) :=
  univ.erase 0

private def ss (A : Finset (ZMod 17)) : ℕ :=
  ((A ×ˢ A).image (fun p ↦ p.1 + p.2)).card

private def pp (A : Finset (ZMod 17)) : ℕ :=
  ((A ×ˢ A).image (fun p ↦ p.1 * p.2)).card

private def mulA (t : ZMod 17) (A : Finset (ZMod 17)) : Finset (ZMod 17) :=
  A.image (fun x ↦ t * x)

private def reps : Fin 3 → Finset (Finset (ZMod 17)) :=
  ![{({ 1, 3, 5, 14, 16 } : Finset (ZMod 17))},
    {({ 1, 2, 6, 11, 15 } : Finset (ZMod 17)), ({ 1, 3, 5, 12, 14 } : Finset (ZMod 17))},
    {({ 1, 2, 4, 8, 15 } : Finset (ZMod 17)), ({ 1, 2, 4, 13, 16 } : Finset (ZMod 17)),
      ({ 1, 2, 4, 15, 16 } : Finset (ZMod 17)), ({ 1, 2, 8, 13, 15 } : Finset (ZMod 17))}]

private def target : Fin 3 → ℕ × ℕ :=
  ![(9, 10), (11, 9), (12, 8)]

private def orbit (i : Fin 3) : Finset (Finset (ZMod 17)) :=
  ((dom ×ˢ reps i).image (fun p ↦ mulA p.1 p.2))

private def counts : Fin 3 → ℕ :=
  ![16, 32, 64]

private abbrev F :=
  ZMod 17

private def fine (A : Finset F) : Prop :=
  (∃ i : Fin 3, (target i).1 ≤ ss A ∧ (target i).2 ≤ pp A) ∧
    (∀ i : Fin 3, (ss A, pp A) = target i ↔ A ∈ orbit i)

private def admits (A : Finset F) : Bool :=
  let x := ss A;
  let y := pp A;
  decide
    ((∃ i : Fin 3, (target i).1 ≤ x ∧ (target i).2 ≤ y) ∧
      (∀ i : Fin 3, (x, y) = target i → A ∈ orbit i))

private def samples (x : Fin 17) : Finset (Finset F) :=
  ((univ.filter (fun t : F ↦ x.val < t.val)).powersetCard 4).image
    (fun L ↦ insert (x.val : F) L)

private theorem allSamples (A : Finset F) (z : 0 ∉ A) (c : A.card = 5) :
    ∃ x : Fin 17, x ≠ 0 ∧ A ∈ samples x := by
  have ha : A.Nonempty := card_pos.mp (by
  omega); let U := A.image ZMod.val
  let m := U.min' (ha.image _); have hm : m ∈ U := min'_mem _ _;
  obtain ⟨t, ht, vt⟩ := mem_image.mp hm; let x : Fin 17 := ⟨t.val, t.val_lt⟩;
  have nz : t ≠ 0 := fun e ↦ z (e ▸ ht); have vx : (x.val : F) = t := ZMod.natCast_zmod_val t
  refine ⟨x, ?_, mem_image.mpr ⟨A.erase t, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · intro e; have v := congrArg Fin.val e; change t.val = 0 at v;
    exact nz ((ZMod.val_eq_zero t).mp v)
  · intro b hb; obtain ⟨ne, mem⟩ := mem_erase.mp hb; apply mem_filter.mpr;
    refine ⟨mem_univ _, ?_⟩; have le : m ≤ b.val := min'_le U _ (mem_image_of_mem _ mem);
    change t.val < b.val; rw [← vt] at le;
    exact lt_of_le_of_ne le (fun eq ↦ ne (ZMod.val_injective _ eq.symm))
  · rw [card_erase_of_mem ht, c]
  · rw [vx, insert_erase ht]

private def tails (x : Fin 17) :=
  (univ.filter (fun t : F ↦ x.val < t.val)).powersetCard 4

private theorem sound (x : Fin 17)
    (cert : ((tails x).filter (fun A ↦ admits (insert (x.val : F) A) = false)).card = 0) :
    ∀ A ∈ samples x, admits A = true := by
  intro A h; obtain ⟨B, hB, rfl⟩ := mem_image.mp h
  by_contra! b; exact filter_eq_empty_iff.mp (card_eq_zero.mp cert) hB (by simpa using b)

private theorem case1 : ∀ A ∈ samples 1, admits A = true :=
  sound _ (by decide +kernel)

private theorem case2 : ∀ A ∈ samples 2, admits A = true :=
  sound _ (by decide +kernel)

private theorem case3 : ∀ A ∈ samples 3, admits A = true :=
  sound _ (by decide +kernel)

private theorem case4 : ∀ A ∈ samples 4, admits A = true :=
  sound _ (by decide +kernel)

private theorem case5 : ∀ A ∈ samples 5, admits A = true :=
  sound _ (by decide +kernel)

private theorem case6 : ∀ A ∈ samples 6, admits A = true :=
  sound _ (by decide +kernel)

private theorem case7 : ∀ A ∈ samples 7, admits A = true :=
  sound _ (by decide +kernel)

private theorem case8 : ∀ A ∈ samples 8, admits A = true :=
  sound _ (by decide +kernel)

private theorem case9 : ∀ A ∈ samples 9, admits A = true :=
  sound _ (by decide +kernel)

private theorem case10 : ∀ A ∈ samples 10, admits A = true :=
  sound _ (by decide +kernel)

private theorem case11 : ∀ A ∈ samples 11, admits A = true :=
  sound _ (by decide +kernel)

private theorem case12 : ∀ A ∈ samples 12, admits A = true :=
  sound _ (by decide +kernel)

private theorem case13 : ∀ A ∈ samples 13, admits A = true :=
  sound _ (by decide +kernel)

private theorem case14 : ∀ A ∈ samples 14, admits A = true :=
  sound _ (by decide +kernel)

private theorem case15 : ∀ A ∈ samples 15, admits A = true :=
  sound _ (by decide +kernel)

private theorem case16 : ∀ A ∈ samples 16, admits A = true :=
  sound _ (by decide +kernel)

private theorem classify (A : Finset F) (z : 0 ∉ A) (h : A.card = 5) : fine A := by
  obtain ⟨x, hx, h⟩ := allSamples A z h;
  have cert : ∀ x : Fin 17, x ≠ 0 → ∀ A ∈ samples x, admits A = true := by
    intro i; fin_cases i
    · simp
    · intro _; exact case1
    · intro _; exact case2
    · intro _; exact case3
    · intro _; exact case4
    · intro _; exact case5
    · intro _; exact case6
    · intro _; exact case7
    · intro _; exact case8
    · intro _; exact case9
    · intro _; exact case10
    · intro _; exact case11
    · intro _; exact case12
    · intro _; exact case13
    · intro _; exact case14
    · intro _; exact case15
    · intro _; exact case16
  have eqB := cert x hx A h; unfold admits at eqB; obtain ⟨a, b⟩ := of_decide_eq_true eqB;
  refine ⟨a, fun i ↦ ⟨b i, ?_⟩⟩; intro mem;
  have rev : ∀ i : Fin 3, ((orbit i).filter (fun A ↦ (ss A, pp A) ≠ target i)).card = 0 := by
    decide +kernel
  by_contra bad; exact filter_eq_empty_iff.mp (card_eq_zero.mp (rev i)) mem bad

/-- **Sharp sum and product growth for five nonzero residues modulo 17**

Among five-element subsets $A$ of $\mathbb F_{17}^{\times}$, the minimal attainable
pairs $(|A+A|,|A\cdot A|)$ in coordinatewise order are $(9,10),(11,9),(12,8)$.
They occur for 16, 32 and 64 sets, respectively. Up to nonzero scalar multiplication
the first has representative $\{1,3,5,14,16\}$; the second has $\{1,2,6,11,15\}$ and
$\{1,3,5,12,14\}$. The third has $\{1,2,4,8,15\}$, $\{1,2,4,13,16\}$, $\{1,2,4,15,16\}$
and $\{1,2,8,13,15\}$. Each of the seven disjoint orbits has sixteen elements.
In particular $\max(|A+A|,|A\cdot A|)\ge10$, with equality possible.

Source: Emmanuel Kowalski, [Introduction to additive combinatorics](https://people.math.ethz.ch/~kowalski/additive-combinatorics.pdf#page=83),
§3.2, Theorem 3.2.1 and equation (3.7), p. 79. The sharp growth pairs and all sets
attaining them over this field are derived here. -/
public theorem sharp_sum_and_product_growth_of_five_nonzero_residues_modulo_seventeen :
    let dom : Finset (ZMod 17) := univ.erase 0
    let ss (A : Finset (ZMod 17)) : ℕ := ((A ×ˢ A).image (fun p ↦ p.1 + p.2)).card
    let pp (A : Finset (ZMod 17)) : ℕ := ((A ×ˢ A).image (fun p ↦ p.1 * p.2)).card
    let mulA (t : ZMod 17) (A : Finset (ZMod 17)) : Finset (ZMod 17) :=
      A.image (fun x ↦ t * x)
    let reps : Fin 3 → Finset (Finset (ZMod 17)) :=
      ![{({ 1, 3, 5, 14, 16 } : Finset (ZMod 17))},
        {({ 1, 2, 6, 11, 15 } : Finset (ZMod 17)), ({ 1, 3, 5, 12, 14 } : Finset (ZMod 17))},
        {({ 1, 2, 4, 8, 15 } : Finset (ZMod 17)), ({ 1, 2, 4, 13, 16 } : Finset (ZMod 17)),
          ({ 1, 2, 4, 15, 16 } : Finset (ZMod 17)), ({ 1, 2, 8, 13, 15 } : Finset (ZMod 17))}]
    let target : Fin 3 → ℕ × ℕ := ![(9, 10), (11, 9), (12, 8)]
    let orbit (i : Fin 3) : Finset (Finset (ZMod 17)) :=
      ((dom ×ˢ reps i).image (fun p ↦ mulA p.1 p.2))
    let counts : Fin 3 → ℕ := ![16, 32, 64]
    (∀ A : Finset (ZMod 17),
        0 ∉ A →
          A.card = 5 →
            (∃ i : Fin 3, (target i).1 ≤ ss A ∧ (target i).2 ≤ pp A) ∧
              (∀ i : Fin 3, (ss A, pp A) = target i ↔ A ∈ orbit i)) ∧
      (∀ i : Fin 3, (orbit i).card = counts i) ∧
        (∀ i : Fin 3, ∀ A ∈ orbit i, 0 ∉ A ∧ A.card = 5) ∧
          ∀ i : Fin 3, ∀ A ∈ reps i, ∀ B ∈ reps i, ∀ t ∈ dom, mulA t A = B → t = 1 ∧ A = B := by
  intro dom ss pp mulA reps target orbit counts
  refine ⟨classify, by decide +kernel, ?_, ?_⟩
  · intro i A h; change A ∈ MetaMathlibExt.orbit i at h;
    have eq :
      ∀ i : Fin 3,
        ((MetaMathlibExt.orbit i).filter (fun A ↦ ¬(0 ∉ A ∧ A.card = 5))).card = 0 :=
      by decide +kernel
    by_contra bad; exact filter_eq_empty_iff.mp (card_eq_zero.mp (eq i)) h bad
  · intro i A ha B hb t ht e; change A ∈ MetaMathlibExt.reps i at ha;
    change B ∈ MetaMathlibExt.reps i at hb; change t ∈ MetaMathlibExt.dom at ht;
    have eq :
      ∀ i : Fin 3,
        (((MetaMathlibExt.reps i ×ˢ MetaMathlibExt.reps i) ×ˢ MetaMathlibExt.dom).filter
              (fun p ↦
                MetaMathlibExt.mulA p.2 p.1.1 = p.1.2 ∧ ¬(p.2 = 1 ∧ p.1.1 = p.1.2))).card =
          0 :=
      by decide +kernel
    by_contra bad;
    have m :
      ((A, B), t) ∈ (MetaMathlibExt.reps i ×ˢ MetaMathlibExt.reps i) ×ˢ MetaMathlibExt.dom :=
      mem_product.mpr ⟨mem_product.mpr ⟨ha, hb⟩, ht⟩;
    exact filter_eq_empty_iff.mp (card_eq_zero.mp (eq i)) m ⟨e, bad⟩

end MetaMathlibExt
