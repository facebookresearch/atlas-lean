/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Quaternion and exceptional good-basis parameters over four dyadic rings -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private noncomputable def v2 (i : Fin 4) (x : ZMod (2 ^ (i.val + 1))) : Fin (i.val + 2) :=
  univ.sup (fun h : Fin (i.val + 2) ↦ if 2 ^ h.val ∣ x.val then h else 0)

private noncomputable def height (i : Fin 4) (d : ℕ)
    (x : Fin (d + 1) → ZMod (2 ^ (i.val + 1))) : Fin (i.val + 2) :=
  univ.inf' univ_nonempty (fun j ↦ v2 i (x j))

private def pop (r d h : ℕ) : ℕ :=
  (2 ^ (r - h)) ^ d - (if h < r then (2 ^ (r - (h + 1))) ^ d else 0)

private def zeroes (i : Fin 4)
    (z : (Fin 3 → ZMod (2 ^ (i.val + 1))) × (Fin 6 → ZMod (2 ^ (i.val + 1)))) : Prop :=
  ∀ a b, z.1 a * z.2 b = 0

private def kind (r h k : ℕ) : Fin 4 :=
  if h = r then (if k = r then 3 else 1) else (if k = r then 2 else 0)

private def tot : Fin 4 → ℕ :=
  ![71, 4600, 294848, 18873856]

private def mix : Fin 4 → ℕ :=
  ![0, 441, 32193, 2092545]

private def changeB (i : Fin 4)
    (a :
      (Fin 3 → ZMod (2 ^ (i.val + 1))) ×
        (Fin 3 → ZMod (2 ^ (i.val + 1))) × (Fin 3 → ZMod (2 ^ (i.val + 1)))) :
    (Fin 3 → ZMod (2 ^ (i.val + 1))) × (Fin 6 → ZMod (2 ^ (i.val + 1))) :=
  (a.2.2, ![a.1 0, a.1 1, a.1 2, a.2.2 0 - a.2.1 0, a.2.2 1 - a.2.1 1, a.2.2 2 - a.2.1 2])

private abbrev R (i : Fin 4) :=
  ZMod (2 ^ (i.val + 1))

private abbrev H (i : Fin 4) :=
  Fin (i.val + 2)

private abbrev V (i : Fin 4) (d : ℕ) :=
  Fin (d + 1) → R i

private abbrev Pairs (i : Fin 4) :=
  V i 2 × V i 5

private theorem scalar (i : Fin 4) :
    (∀ x y : R i, x * y = 0 ↔ i.val + 1 ≤ (v2 i x).val + (v2 i y).val) ∧
      (∀ x : R i, (v2 i x).val = i.val + 1 ↔ x = 0) ∧
        (∀ h : H i,
          (univ.filter (fun x : R i ↦ h ≤ v2 i x)).card = 2 ^ (i.val + 1 - h.val)) :=
  by fin_cases i <;> decide +kernel

private theorem geH (i : Fin 4) (d : ℕ) (x : V i d) (h : H i) :
    h ≤ height i d x ↔ ∀ j, h ≤ v2 i (x j) := by simp [height, le_inf'_iff]

private theorem cardGe (i : Fin 4) (d : ℕ) (h : H i) :
    (univ.filter (fun x : V i d ↦ h ≤ height i d x)).card =
      (2 ^ (i.val + 1 - h.val)) ^ (d + 1) := by
  let e : { x : V i d // h ≤ height i d x } ≃ (Fin (d + 1) → { t : R i // h ≤ v2 i t }) :=
    { toFun := fun x j ↦ ⟨x.val j, (geH _ _ _ _).mp x.property j⟩,
      invFun := fun x ↦ ⟨fun j ↦ (x j).val, (geH _ _ _ _).mpr (fun j ↦ (x j).property)⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype,
    Fintype.card_fin, (scalar i).2.2]

private theorem cardH (i : Fin 4) (d : ℕ) (h : H i) :
    (univ.filter (fun x : V i d ↦ height i d x = h)).card = pop (i.val + 1) (d + 1) h.val := by
  by_cases hh : h.val < i.val + 1
  · let j : H i := ⟨h.val + 1, by omega⟩;
    let s := univ.filter (fun x : V i d ↦ h ≤ height i d x);
    let t := univ.filter (fun x : V i d ↦ j ≤ height i d x)
    have sub : t ⊆ s := by
      intro x hx; apply mem_filter.mpr
      exact ⟨mem_univ _, le_trans (by change h.val ≤ h.val + 1; omega) (mem_filter.mp hx).2⟩
    have eq : univ.filter (fun x : V i d ↦ height i d x = h) = s \ t := by
      ext x
      simp only [s, t, mem_sdiff, mem_filter, mem_univ, true_and];
      change _ ↔ h.val ≤ (height i d x).val ∧ ¬h.val + 1 ≤ (height i d x).val;
      rw [← Fin.val_eq_val]; omega
    rw [eq, card_sdiff_of_subset sub]; change (univ.filter _).card - (univ.filter _).card = _;
    rw [cardGe i d h, cardGe i d j]; simp [j, pop, hh]
  · have eq :
      univ.filter (fun x : V i d ↦ height i d x = h) =
        univ.filter (fun x : V i d ↦ h ≤ height i d x) := by
      ext x; simp only [mem_filter, mem_univ, true_and, ← Fin.val_eq_val]
      change _ ↔ h.val ≤ (height i d x).val; have e := (height i d x).isLt; omega
    rw [eq, cardGe]; simp [pop, hh]

private theorem heightZero (i : Fin 4) (d : ℕ) (x : V i d) :
    (height i d x).val = i.val + 1 ↔ x = 0 := by
  let top : H i := ⟨i.val + 1, by omega⟩;
  have h1 : (height i d x).val = i.val + 1 ↔ top ≤ height i d x := by
    change _ ↔ i.val + 1 ≤ (height i d x).val; have e := (height i d x).isLt; omega
  rw [h1, geH]; constructor
  · intro h; funext j; apply ((scalar i).2.1 _).mp; have lt := (v2 i (x j)).isLt;
    have e : i.val + 1 ≤ (v2 i (x j)).val := h j; omega
  · rintro rfl j; change i.val + 1 ≤ (v2 i 0).val; rw [((scalar i).2.1 _).mpr rfl]

private theorem iffGood (i : Fin 4) (z : Pairs i) :
    zeroes i z ↔ i.val + 1 ≤ (height i 2 z.1).val + (height i 5 z.2).val := by
  obtain ⟨a, _, ha⟩ :=
    exists_mem_eq_inf' (univ_nonempty : (univ : Finset (Fin 3)).Nonempty)
      (fun a ↦ v2 i (z.1 a));
  obtain ⟨b, _, hb⟩ :=
    exists_mem_eq_inf' (univ_nonempty : (univ : Finset (Fin 6)).Nonempty)
      (fun b ↦ v2 i (z.2 b));
  change height i 2 z.1 = v2 i (z.1 a) at ha; change height i 5 z.2 = v2 i (z.2 b) at hb
  constructor
  · intro h; rw [ha, hb]; exact ((scalar i).1 _ _).mp (h a b)
  · intro h a b; apply ((scalar i).1 _ _).mpr;
    exact le_trans h (Nat.add_le_add ((geH _ _ _ _).mp le_rfl a) ((geH _ _ _ _).mp le_rfl b))

private theorem sumH (i : Fin 4) (d : ℕ) (f : H i → ℕ) :
    (∑ x : V i d, f (height i d x)) = ∑ h : H i, pop (i.val + 1) (d + 1) h.val * f h := by
  rw [←
    sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := height i d) (fun _ _ ↦ mem_univ _)
      (fun x ↦ f (height i d x))];
  apply sum_congr rfl; intro h _;
  calc
    _ = ∑ x ∈ univ.filter (fun x : V i d ↦ height i d x = h), f h := by
      apply sum_congr rfl
      intro x hx; rw [(mem_filter.mp hx).2]
    _ = _ := by rw [sum_const, cardH]; rfl

private def num (i : Fin 4) (W : H i → H i → Bool) :=
  ∑ h : H i, ∑ k : H i, if W h k then pop (i.val + 1) 3 h.val * pop (i.val + 1) 6 k.val else 0

private theorem weighted (i : Fin 4) (W : H i → H i → Bool) :
    Nat.card { z : Pairs i // W (height i 2 z.1) (height i 5 z.2) } = num i W := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type];
  dsimp only; have row (h : H i) := sumH i 5 (fun k ↦ if W h k then 1 else 0); simp_rw [row];
  rw [sumH i 2 (fun h ↦ ∑ k : H i, pop (i.val + 1) 6 k.val * (if W h k then 1 else 0))];
  unfold num; apply sum_congr rfl; intro h _; rw [mul_sum]; apply sum_congr rfl; intro k _;
  split_ifs <;> simp

private def admitted (i : Fin 4) (h k : H i) : Bool :=
  i.val + 1 ≤ h.val + k.val

private theorem ns (i : Fin 4) :
    num i (admitted i) = tot i ∧
      ∀ t : Fin 4,
        num i (fun h k ↦ admitted i h k && decide (kind (i.val + 1) h.val k.val = t)) =
          (![mix i, (2 ^ (i.val + 1)) ^ 6 - 1, (2 ^ (i.val + 1)) ^ 3 - 1, 1] : Fin 4 → ℕ) t :=
  by fin_cases i <;> decide +kernel

private theorem countAll (i : Fin 4) : Nat.card { z : Pairs i // zeroes i z } = tot i := by
  have e :
    { z : Pairs i // zeroes i z } ≃
      { z : Pairs i // admitted i (height i 2 z.1) (height i 5 z.2) } :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun z ↦ by simpa [admitted] using iffGood i z)
  rw [Nat.card_congr e, weighted, (ns i).1]

private theorem countKind (i : Fin 4) (t : Fin 4) :
    Nat.card
        { z : Pairs i //
          zeroes i z ∧ kind (i.val + 1) (height i 2 z.1).val (height i 5 z.2).val = t } =
      (![mix i, (2 ^ (i.val + 1)) ^ 6 - 1, (2 ^ (i.val + 1)) ^ 3 - 1, 1] : Fin 4 → ℕ) t := by
  let W := fun h k : H i ↦ admitted i h k && decide (kind (i.val + 1) h.val k.val = t)
  have e :
    { z : Pairs i //
        zeroes i z ∧ kind (i.val + 1) (height i 2 z.1).val (height i 5 z.2).val = t } ≃
      { z : Pairs i // W (height i 2 z.1) (height i 5 z.2) } :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun z ↦ by simp [W, admitted, iffGood])
  rw [Nat.card_congr e, weighted]; exact (ns i).2 t

private theorem bijCh (i : Fin 4) : Function.Bijective (changeB i) := by
  let inv : Pairs i → (V i 2 × V i 2 × V i 2) := fun z ↦
    (![z.2 0, z.2 1, z.2 2], ![z.1 0 - z.2 3, z.1 1 - z.2 4, z.1 2 - z.2 5], z.1)
  have l : Function.LeftInverse inv (changeB i) := by
    rintro ⟨a, b, c⟩; apply Prod.ext
    · funext j; fin_cases j <;> rfl
    · apply Prod.ext
      · funext j; fin_cases j <;> simp [inv, changeB]
      · rfl
  have r : Function.RightInverse inv (changeB i) := by
    rintro ⟨a, b⟩; apply Prod.ext
    · rfl
    · funext j; fin_cases j <;> simp [inv, changeB]
  exact ⟨l.injective, r.surjective⟩

/-- **Quaternion and exceptional good-basis parameters over four dyadic rings**

For $R=\mathbb Z/2^r$ with $1\le r\le4$, set $P=(u',v',w')$ and
$Q=(a,b,c,u'-u,v'-v,w'-w)$. This is a bijective change of the nine coefficients in a
good basis. The associativity equations are $P_iQ_j=0$ for every $i,j$. For a vector
let its content be the least of its coordinate valuations, assigning valuation $r$ to
zero. If $P,Q$ have contents $h,k$, the equations hold exactly when $h+k\ge r$.
There are $2^{(r-h)d}-2^{(r-h-1)d}$ vectors of length $d$ and content $h<r$, and
one of content $r$; multiplying the two counts gives the size at each admissible pair.

At moduli $2,4,8,16$ the numbers of admissible choices are $71,4600,294848,18873856$.
Of these $0,441,32193,2092545$ respectively have both vectors nonzero. At modulus
$n=2^r$, the cases $P=0,Q\ne0$ and $P\ne0,Q=0$ have $n^6-1$ and $n^3-1$ choices;
both vanish once. These counts concern coefficients in a chosen basis, not isomorphism
classes of algebras.

Source: John Voight, [Characterizing quaternion rings over an arbitrary base](https://jvoight.github.io/articles/quatchar-052618.pdf#page=15),
Proposition 4.1, equations (U) and (4.2), Remark 4.3 and Example 4.6, p. 15. The
content criteria and counts over the four finite rings are derived here. -/
public theorem quaternion_and_exceptional_good_basis_parameters_over_four_dyadic_rings :
    let v2 (i : Fin 4) (x : ZMod (2 ^ (i.val + 1))) : Fin (i.val + 2) :=
      univ.sup (fun h : Fin (i.val + 2) ↦ if 2 ^ h.val ∣ x.val then h else 0)
    let height (i : Fin 4) (d : ℕ) (x : Fin (d + 1) → ZMod (2 ^ (i.val + 1))) :
      Fin (i.val + 2) := univ.inf' univ_nonempty (fun j ↦ v2 i (x j))
    let pop (r d h : ℕ) : ℕ :=
      (2 ^ (r - h)) ^ d - (if h < r then (2 ^ (r - (h + 1))) ^ d else 0)
    let zeroes (i : Fin 4)
      (z : (Fin 3 → ZMod (2 ^ (i.val + 1))) × (Fin 6 → ZMod (2 ^ (i.val + 1)))) : Prop :=
      ∀ a b, z.1 a * z.2 b = 0
    let kind (r h k : ℕ) : Fin 4 :=
      if h = r then (if k = r then 3 else 1) else (if k = r then 2 else 0)
    let tot : Fin 4 → ℕ := ![71, 4600, 294848, 18873856]
    let mix : Fin 4 → ℕ := ![0, 441, 32193, 2092545]
    let changeB (i : Fin 4)
      (a :
        (Fin 3 → ZMod (2 ^ (i.val + 1))) ×
          (Fin 3 → ZMod (2 ^ (i.val + 1))) × (Fin 3 → ZMod (2 ^ (i.val + 1)))) :
      (Fin 3 → ZMod (2 ^ (i.val + 1))) × (Fin 6 → ZMod (2 ^ (i.val + 1))) :=
      (a.2.2, ![a.1 0, a.1 1, a.1 2, a.2.2 0 - a.2.1 0, a.2.2 1 - a.2.1 1, a.2.2 2 - a.2.1 2])
    ∀ i : Fin 4,
      let r := i.val + 1;
      let n : ℕ := 2 ^ r;
      Function.Bijective (changeB i) ∧
        (∀ d : ℕ,
            ∀ h : Fin (i.val + 2),
              (univ.filter (fun x : Fin (d + 1) → ZMod n ↦ height i d x = h)).card =
                pop r (d + 1) h.val) ∧
          (∀ d : ℕ, ∀ x : Fin (d + 1) → ZMod n, (height i d x).val = r ↔ x = 0) ∧
            (∀ z : (Fin 3 → ZMod n) × (Fin 6 → ZMod n),
                zeroes i z ↔ r ≤ (height i 2 z.1).val + (height i 5 z.2).val) ∧
              Nat.card { z : (Fin 3 → ZMod n) × (Fin 6 → ZMod n) // zeroes i z } = tot i ∧
                ∀ t : Fin 4,
                  Nat.card
                      { z : (Fin 3 → ZMod n) × (Fin 6 → ZMod n) //
                        zeroes i z ∧ kind r (height i 2 z.1).val (height i 5 z.2).val = t } =
                    (![mix i, n ^ 6 - 1, n ^ 3 - 1, 1] : Fin 4 → ℕ) t := by
  intro v2 height pop zeroes kind tot mix changeB i r n
  exact ⟨bijCh i, cardH i, heightZero i, iffGood i, countAll i, countKind i⟩

end MetaMathlibExt
