/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-!
# High-bit pair laws for multiply-add-shift word hashes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21 and Proposition 3.24, pp. 64–65; §3.6, Problem 3.4, p. 74. Vadhan proves
pairwise independence for affine maps over a finite field and defines an approximate pointwise
condition. The multiply-add-shift scheme with odd multipliers modulo a power of two, including
the orbit of a word difference under odd multipliers, is due to Thorup (not read; unverified).
The exact pair counts and their dependence on the inputs are new results proved here.
-/

open Finset Equiv

namespace MathlibExt.Probability.HighBitHashPairLaws

/-- **Residue word.**
A width-$w$ word is a residue modulo $2^w$, with canonical representative in $[0,2^w)$.
Width zero has one word and hence no distinct inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, p. 65, uses finite fields. This word ring need not be a field. -/
public abbrev Word (w : ℕ) := ZMod (2 ^ w)

/-- **Multiply, add, then discard the low bits.**
For unit multiplier $a$ and offset $b$ on width-$w$ words, output the canonical residue of
$ax+b$ divided by $2^s$. For $s≤w$ this is a high-bit value of width $w-s$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, prescribes joint output laws. This modular-word hash is not the
field construction of Proposition 3.24; the multiply-add-shift construction with odd multipliers
is due to Thorup (not read; unverified). -/
@[expose] public def high {w : ℕ} (s : ℕ) (k : (Word w)ˣ × Word w) (x : Word w) :=
  ((k.1 : Word w) * x + k.2).val / 2 ^ s

private theorem sum_split {n a b : ℕ} (hn : n = a * b) (f : ℕ → ℕ) :
    (∑ i : Fin n, f i.val) = ∑ i : Fin a, ∑ j : Fin b, f (j.val + b * i.val) := by
  subst n; rw [← Fintype.sum_prod_type (fun e : Fin a × Fin b ↦ f (e.2.val + b * e.1.val))]
  exact (Equiv.sum_comp finProdFinEquiv (fun i ↦ f i.val)).symm

private theorem sum_word (w : ℕ) (f : ℕ → ℕ) :
    (∑ z : Word w, f z.val) = ∑ j : Fin (2 ^ w), f j.val := by
  apply sum_bij (fun (z : Word w) _ ↦ (⟨z.val, ZMod.val_lt z⟩ : Fin (2 ^ w)))
  · simp
  · intro _ _ _ _ he; exact ZMod.val_injective _ (congrArg Fin.val he)
  · intro j _; exact ⟨(j.val : Word w), mem_univ _, Fin.ext (ZMod.val_natCast_of_lt j.isLt)⟩
  · intros; rfl

private noncomputable def oddEquiv (u : ℕ) : Fin (2 ^ u) ≃ (Word (u + 1))ˣ := by
  let h (i : Fin (2 ^ u)) := ZMod.unitOfCoprime (2 * i.val + 1)
    ((Nat.coprime_two_right.mpr ⟨i.val, rfl⟩).pow_right (u + 1))
  have val (i) : ((h i : Word (u + 1))).val = 2 * i.val + 1 := by
    dsimp only [h]; rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt]
    rw [pow_succ]; have := i.isLt; omega
  apply Equiv.ofBijective h; apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun i j he ↦ Fin.ext ?_, ?_⟩
  · have hh := congrArg (fun z : (Word (u + 1))ˣ ↦ (z : Word (u + 1)).val) he
    simp only [val] at hh; omega
  rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two]; simp

private theorem odd_apply (u : ℕ) (i : Fin (2 ^ u)) :
    (oddEquiv u i : Word (u + 1)) = ((2 * i.val + 1 : ℕ) : Word (u + 1)) := by
  exact ZMod.coe_unitOfCoprime _ ((Nat.coprime_two_right.mpr ⟨i.val, rfl⟩).pow_right _)

/-- **Units are precisely the odd word representatives.**
At positive word width $u+1$ there are $2^u$ choices of multiplier. In particular the
seed type here samples every odd multiplier, not just a family of field elements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, uses a field. This identification of units with odd residues is
for the power-of-two ring used here. -/
public theorem units_odd (u : ℕ) (a : Word (u + 1)) :
    (IsUnit a ↔ Odd a.val) ∧ Fintype.card (Word (u + 1))ˣ = 2 ^ u := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩,
    (Fintype.card_congr (oddEquiv u)).symm.trans (Fintype.card_fin _)⟩
  · obtain ⟨b, rfl⟩ := h
    apply Nat.coprime_two_right.mp
    exact (ZMod.val_coe_unit_coprime b).of_dvd_right (dvd_pow_self _ (by omega))
  · rw [← ZMod.natCast_zmod_val a]
    exact (ZMod.isUnit_iff_coprime ..).mpr ((Nat.coprime_two_right.mpr h).pow_right _)

/-- **Valuation witness for a nonzero word difference.**
Every nonzero width-$w$ difference has canonical value $2^v t$ with $v<w$ and $t$ odd.
Thus all distinct-input cases below are covered, without dividing in the word ring.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, p. 65, treats field differences. The decomposition here uses ordinary integer
divisibility of a word's representative. -/
public theorem valuation {w : ℕ} {x y : Word w} (h : x ≠ y) :
    ∃ v t : ℕ, v < w ∧ Odd t ∧ (y - x).val = 2 ^ v * t := by
  obtain ⟨v, t, ht, he⟩ := Nat.exists_eq_two_pow_mul_odd
    (mt (ZMod.val_eq_zero _).mp (sub_ne_zero.mpr h.symm))
  refine ⟨v, t,?_, ht, he⟩; have hlt := ZMod.val_lt (y - x); rw [he] at hlt
  have pos : 0 < t := by obtain ⟨k, h⟩ := ht; omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ pos).trans_lt hlt)

/-- **Uniform orbit of the word difference.**
Write $w=v+r+1$ and the input difference as $2^v$ times an odd integer. Summing any
natural-valued test over all odd multipliers visits each canonical difference
$2^v(2j+1)$, $0≤j<2^r$, exactly $2^v$ times. This includes the highest valuation $v=w-1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, normalizes a nonzero difference in a field. The orbit of a word
difference under odd multipliers is due to Thorup (not read; unverified). -/
public theorem orbit {w v r t : ℕ} (hw : w = v + r + 1) {δ : Word w} (ht : Odd t)
    (hd : δ.val = 2 ^ v * t) (f : Word w → ℕ) :
    (∑ a : (Word w)ˣ, f (a * δ)) =
      2 ^ v * ∑ j : Fin (2 ^ r), f ((2 ^ v * (2 * j.val + 1) : ℕ) : Word w) := by
  subst w; let u := ZMod.unitOfCoprime t ((Nat.coprime_two_right.mpr ht).pow_right (v + r + 1))
  have eqn : δ = (2 : Word (v + r + 1)) ^ v * u := by rw [← ZMod.natCast_zmod_val δ, hd]; simp [u]
  simp_rw [eqn, mul_left_comm (a := _) (b := (2 : Word (v + r + 1)) ^ v)]
  let g (a : (Word (v + r + 1))ˣ) := f ((2 : Word (v + r + 1)) ^ v * a)
  change (∑ a, g ((Equiv.mulRight u) a)) = _
  rw [Equiv.sum_comp, ← Equiv.sum_comp (oddEquiv (v + r)) g]
  let F (n : ℕ) := f ((2 ^ v * (2 * n + 1) : ℕ) : Word (v + r + 1))
  have h (i : Fin (2 ^ (v + r))) : g (oddEquiv (v + r) i) = F i := by simp [g, F, odd_apply]
  simp_rw [h]; rw [sum_split (pow_add 2 v r) F]
  have per (j : Fin (2 ^ r)) (i : Fin (2 ^ v)) : F (j.val + 2 ^ r * i.val) = F j.val := by
    have hh : 2 ^ v * (2 * (j.val + 2 ^ r * i.val) + 1) =
        2 ^ v * (2 * j.val + 1) + 2 ^ (v + r + 1) * i.val := by rw [pow_succ, pow_add]; ring
    unfold F
    rw [hh, Nat.cast_add, Nat.cast_mul (2 ^ (v + r + 1)), ZMod.natCast_self, zero_mul, add_zero]
  simp_rw [per]; simp [F]

private theorem conditional {w s : ℕ} (x y : Word w) (a b : ℕ) :
    (univ.filter fun k : (Word w)ˣ × Word w ↦ high s k x = a ∧ high s k y = b).card =
    ∑ z : Word w, if z.val / 2 ^ s = a then
      ∑ u : (Word w)ˣ, if (z + u * (y - x)).val / 2 ^ s = b then 1 else 0 else 0 := by
  rw [card_filter, Fintype.sum_prod_type]
  calc _ = ∑ u : (Word w)ˣ, ∑ z : Word w,
      if z.val / 2 ^ s = a ∧ (z + u * (y - x)).val / 2 ^ s = b then 1 else 0 := by
             apply Finset.sum_congr rfl; intro u _
             let e := Equiv.addLeft ((u : Word w) * x)
             apply Fintype.sum_equiv e; intro t
             have h : e t + u * (y - x) = u * y + t := by change u * x + t + u * (y - x) = _; ring
             rw [h]; rfl
       _ = _ := by rw [sum_comm]; apply Finset.sum_congr rfl; intro z _
                   by_cases he : z.val / 2 ^ s = a <;> simp [he]

private theorem stride {w v r : ℕ} (hw : w = v + r + 1) (z : Word w) (f : ℕ → ℕ) :
    (∑ j : Fin (2 ^ r), f (z + ((2 ^ v * (2 * j.val + 1) : ℕ) : Word w)).val) =
      ∑ j : Fin (2 ^ r), f ((z.val + 2 ^ v) % 2 ^ (v + 1) + 2 ^ (v + 1) * j.val) := by
  let D := 2 ^ (v + 1); let h := z.val + 2 ^ v
  have q : 2 ^ w = D * 2 ^ r := by dsimp [D]; rw [← pow_add]; congr 1; omega
  have val (j : Fin (2 ^ r)) : (z + ((2 ^ v * (2 * j.val + 1) : ℕ) : Word w)).val =
      h % D + D * ((h / D + j.val) % 2 ^ r) := by
    have he : z.val + 2 ^ v * (2 * j.val + 1) = h + D * j.val := by
      dsimp [D, h]; rw [pow_succ]; ring
    conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Nat.cast_add, ZMod.val_natCast, he, q, Nat.mod_mul]
    simp [Nat.add_mul_div_left, show 0 < D by dsimp [D]; positivity]
  simp_rw [val]; let sh : Fin (2 ^ r) := ⟨h / D % 2 ^ r, Nat.mod_lt _ (by positivity)⟩
  let e := Equiv.addLeft sh
  apply Fintype.sum_equiv e; intro j
  change f _ = f (h % D + D * (sh + j).val)
  simp [sh, Fin.val_add, Nat.mod_add_mod]

private theorem low_sum {D C R Q b z : ℕ} (hD : 0 < D) (hC : 0 < C) (hz : z < D)
    (hR : R = Q * C) (hb : b < Q) :
    (∑ j : Fin R, if (z + D * j.val) / (D * C) = b then 1 else 0) = C := by
  rw [sum_split hR (fun j ↦ if (z + D * j) / (D * C) = b then 1 else 0)]
  have H (i : Fin Q) (l : Fin C) : (z + D * (l.val + C * i.val)) / (D * C) = i.val := by
    rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hz, zero_add,
      Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt l.isLt, zero_add]
  simp_rw [H]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have eqn (i : Fin Q) : i.val = b ↔ i = ⟨b, hb⟩ := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  simp_rw [eqn]; simp

private theorem high_sum {B C R b z : ℕ} (hB : 0 < B) (hC : 0 < C) (hz : z < B * C)
    (hb : b < C * R) :
    (∑ j : Fin R, if (z + B * C * j.val) / B = b then 1 else 0) =
      if b % C = z / B then 1 else 0 := by
  have lt := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [mul_comm] using hz : z < C * B)
  let t : Fin R := ⟨b / C, (Nat.div_lt_iff_lt_mul hC).mpr (by simpa [mul_comm] using hb)⟩
  have H (j : Fin R) : (z + B * C * j.val) / B = b ↔ b % C = z / B ∧ j = t := by
    rw [mul_assoc, Nat.add_mul_div_left _ _ hB]; constructor
    · intro he; rw [← he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]; refine ⟨rfl, Fin.ext ?_⟩
      change j.val = b / C; rw [← he, Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt lt, zero_add]
    · rintro ⟨hh, rfl⟩; change z / B + C * (b / C) = b; rw [← hh, Nat.mod_add_div]
  simp_rw [H]; by_cases hh : b % C = z / B <;> simp [hh]

private theorem bin_sum {w m s : ℕ} (hw : w = m + s) (a : Fin (2 ^ m)) (k : ℕ) :
    (∑ z : Word w, if z.val / 2 ^ s = a.val then k else 0) = 2 ^ s * k := by
  rw [sum_word w (fun z ↦ if z / 2 ^ s = a.val then k else 0),
    sum_split (show 2 ^ w = 2 ^ m * 2 ^ s by rw [hw, pow_add])
      (fun z ↦ if z / 2 ^ s = a.val then k else 0)]
  simp +contextual [Nat.add_mul_div_left, Nat.div_eq_of_lt (Fin.isLt _), ← Fin.ext_iff]

/-- **One-key uniformity from the offset.**
At any fixed unit multiplier on $w=m+s$ bits, each $m$-bit value occurs for exactly
$2^s$ offsets at any one input, hence has probability $2^{-m}$. The statement includes $w=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, requires uniform marginals. Here uniformity comes from
translating the whole word before retaining its high bits. -/
public theorem marginal {w m s : ℕ} (hw : w = m + s) (u : (Word w)ˣ) (x : Word w)
    (a : Fin (2 ^ m)) : let C := (univ.filter fun b ↦ high s (u, b) x = a.val).card
    C = 2 ^ s ∧ (C : ℚ) / Fintype.card (Word w) = 1 / (2 : ℚ) ^ m := by
  intro C
  have hh : C = 2 ^ s := by
    change (univ.filter _).card = _; rw [card_filter]
    calc _ = ∑ z : Word w, if z.val / 2 ^ s = a.val then 1 else 0 :=
               Equiv.sum_comp (Equiv.addLeft ((u : Word w) * x))
                 (fun z ↦ if z.val / 2 ^ s = a.val then 1 else 0)
         _ = _ := by simpa only [mul_one] using bin_sum hw a 1
  exact ⟨hh, by rw [hh, ZMod.card, hw, pow_add]; push_cast; field_simp⟩

/-- **Uniform high-bit pairs below the discarded-bit threshold.**
For a $w=m+s$ bit word, suppose the canonical input difference has the form $2^v t$ with
$t$ odd, $v<s$, and $w=v+r+1$. Each prescribed pair of $m$-bit outputs then has exactly
$2^s2^v2^{s-v-1}$ seeds and probability $1/2^{2m}$, including $m=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, gives the fixed-pair benchmark. Uniformity for this range of word
differences is proved here using the offset and the orbit. -/
public theorem low {w m s v r t : ℕ} (hw : w = m + s) (hr : w = v + r + 1) (hs : v < s)
    (x y : Word w) (ht : Odd t) (hd : (y - x).val = 2 ^ v * t) (a b : Fin (2 ^ m)) :
    let C := (univ.filter fun k : (Word w)ˣ × Word w ↦ high s k x = a.val ∧ high s k y = b.val).card
    C = 2 ^ s * (2 ^ v * 2 ^ (s - v - 1)) ∧
      (C : ℚ) / Fintype.card ((Word w)ˣ × Word w) = 1 / (2 : ℚ) ^ (2 * m) := by
  intro C; let c := s - v - 1
  have hB : 2 ^ s = 2 ^ (v + 1) * 2 ^ c := by rw [← pow_add]; congr 1; dsimp [c]; omega
  have hR : 2 ^ r = 2 ^ m * 2 ^ c := by rw [← pow_add]; congr 1; dsimp [c]; omega
  have fiber (z : Word w) :
      (∑ u : (Word w)ˣ, if (z + u * (y - x)).val / 2 ^ s = b.val then 1 else 0) =
        2 ^ v * 2 ^ c := by
    rw [orbit hr ht hd (fun δ ↦ if (z + δ).val / 2 ^ s = b.val then 1 else 0)]
    rw [stride hr z (fun n ↦ if n / 2 ^ s = b.val then 1 else 0), hB]
    rw [low_sum (by positivity) (by positivity) (Nat.mod_lt _ (by positivity)) hR b.isLt]
  have count : C = _ := (conditional x y a.val b.val (s := s))
  simp_rw [fiber] at count; rw [bin_sum hw] at count; refine ⟨count, ?_⟩
  rw [count, Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card, hr,
    Nat.totient_prime_pow_succ Nat.prime_two]
  push_cast; have hh : s + v + c + 2 * m = v + r + (v + r + 1) := by dsimp [c]; omega
  field_simp; simpa only [← pow_add] using congrArg (fun n ↦ (2 : ℚ) ^ n) hh

/-- **The high-difference shell at or above the threshold.**
For $w=m+s=v+r+1$ and $v≥s$, suppose $y-x$ has canonical value $2^v t$ with $t$ odd.
The high outputs $a,b$ are compatible exactly when $b≡a+2^{v-s}$ modulo $2^{v-s+1}$,
i.e. their modular difference has valuation $v-s$. Each compatible pair has $2^{s+v}$
seeds and probability $1/2^{m+r}$; all others are impossible. This includes $s=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, gives independent pairs for affine field maps. This restricted
high-bit support for odd word multipliers is proved here. -/
public theorem upper {w m s v r t : ℕ} (hw : w = m + s) (hr : w = v + r + 1) (hs : s ≤ v)
    (x y : Word w) (ht : Odd t) (hd : (y - x).val = 2 ^ v * t) (a b : Fin (2 ^ m)) :
    let ok := b.val % 2 ^ (v - s + 1) = (a.val + 2 ^ (v - s)) % 2 ^ (v - s + 1)
    let C := (univ.filter fun k : (Word w)ˣ × Word w ↦ high s k x = a.val ∧ high s k y = b.val).card
    C = (if ok then 2 ^ (s + v) else 0) ∧ (C : ℚ) / Fintype.card ((Word w)ˣ × Word w) =
      if ok then 1 / (2 : ℚ) ^ (m + r) else 0 := by
  intro ok C; let d := v - s
  have hdv : 2 ^ v = 2 ^ s * 2 ^ d := by rw [← pow_add]; congr 1; dsimp [d]; omega
  have hD : 2 ^ (v + 1) = 2 ^ s * 2 ^ (d + 1) := by rw [← pow_add]; congr 1; dsimp [d]; omega
  have hM : 2 ^ m = 2 ^ (d + 1) * 2 ^ r := by rw [← pow_add]; congr 1; dsimp [d]; omega
  have fiber (z : Word w) (hz : z.val / 2 ^ s = a.val) :
      (∑ u : (Word w)ˣ, if (z + u * (y - x)).val / 2 ^ s = b.val then 1 else 0) =
        if ok then 2 ^ v else 0 := by
    rw [orbit hr ht hd (fun δ ↦ if (z + δ).val / 2 ^ s = b.val then 1 else 0)]
    rw [stride hr z (fun n ↦ if n / 2 ^ s = b.val then 1 else 0), hD]
    rw [high_sum (by positivity) (by positivity) (Nat.mod_lt _ (by positivity)) (hM ▸ b.isLt),
      Nat.mod_mul_right_div_self, hdv, Nat.add_mul_div_left _ _ (by positivity), hz]
    by_cases h : ok <;> simp_all [ok, d]
  have H := conditional (s := s) x y a.val b.val
  change C = _ at H; simp +contextual only [fiber] at H; rw [bin_sum hw] at H
  refine ⟨?_, ?_⟩
  · rw [H]; by_cases hh : ok <;> simp only [hh, ite_true, ite_false, pow_add, mul_zero]
  rw [H, Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card, hr,
    Nat.totient_prime_pow_succ Nat.prime_two]
  split_ifs; · push_cast; field_simp; have hh : s + v + (m + r) = v + r + (v + r + 1) := by omega
               simpa only [← pow_add] using congrArg (fun n ↦ (2 : ℚ) ^ n) hh
  · simp

private theorem exclusion (a d : ℕ) : a % 2 ^ (d + 1) ≠ (a + 2 ^ d) % 2 ^ (d + 1) := by
  intro he; have hh : a + 0 ≡ a + 2 ^ d [MOD 2 ^ (d + 1)] := by rw [Nat.add_zero]; exact he
  have hz := Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) hh
  have hp : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  change 0 % _ = _ at hz; rw [Nat.zero_mod, Nat.mod_eq_of_lt hp] at hz
  have := Nat.two_pow_pos d; omega

/-- **Exact collision rate at every input displacement.**
For two inputs whose difference has valuation $v<w=m+s$, the fraction of all unit-slope,
full-offset seeds with equal high bits is $2^{-m}$ when $v<s$ and zero otherwise. Thus no
collision occurs for distinct inputs when $m=w$; if $m=0$ every seed collides. Fixing the
offset to zero instead is not this sampling law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, p. 64, distinguishes collision bounds from uniform pairs. This sharp word-hash collision
formula follows from the two valuation regimes proved here. -/
public theorem collision {w m s v r t : ℕ} (hw : w = m + s) (hr : w = v + r + 1)
    (x y : Word w) (ht : Odd t) (hd : (y - x).val = 2 ^ v * t) :
    ((univ.filter fun k ↦ high s k x = high s k y).card : ℚ) / Fintype.card ((Word w)ˣ × Word w) =
      if v < s then 1 / (2 : ℚ) ^ m else 0 := by
  let K := (Word w)ˣ × Word w
  let out (k : K) (z : Word w) : Fin (2 ^ m) :=
    ⟨high s k z, (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [← pow_add, ← hw]; exact ZMod.val_lt _)⟩
  let E := univ.filter fun k : K ↦ high s k x = high s k y
  have sumD : E.card = ∑ a : Fin (2 ^ m),
      (univ.filter fun k : K ↦ high s k x = a.val ∧ high s k y = a.val).card := by
    have H := sum_card_fiberwise_eq_card_filter E univ (fun k ↦ out k x)
    calc _ = ∑ a, (E.filter fun k ↦ out k x = a).card := by simpa using H.symm
         _ = _ := by apply Finset.sum_congr rfl; intro a _; congr 1; ext k
                     simp [E, Fin.ext_iff, out]; grind
  change (E.card : ℚ) / _ = _; rw [sumD, Nat.cast_sum, sum_div]; by_cases hs : v < s
  · calc _ = ∑ _a : Fin (2 ^ m), 1 / (2 : ℚ) ^ (2 * m) :=
               Finset.sum_congr rfl fun a _ ↦ (low hw hr hs x y ht hd a a).2
         _ = _ := by simp [hs, two_mul, pow_add]
  · rw [ite_eq_right hs]; apply sum_eq_zero; intro a _
    exact (upper hw hr (by omega) x y ht hd a a).2.trans (ite_eq_right (exclusion a.val (v - s)))

end MathlibExt.Probability.HighBitHashPairLaws
