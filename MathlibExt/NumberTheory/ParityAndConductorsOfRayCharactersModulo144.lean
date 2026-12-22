/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Divisors
import Mathlib

/-! # Rational ray-character conductors at modulus 144 -/

namespace MetaMathlibExt
open Finset
private abbrev A :=
  ZMod 2 × ZMod 4 × ZMod 6

private instance decUnique (p : A → Prop) [DecidablePred p] : Decidable (∃! x, p x) := by
  unfold ExistsUnique; infer_instance

private def enc (x : A) : ZMod 144 :=
  ((81 * (15 ^ x.1.val * 3 ^ x.2.1.val % 16) + 64 * (2 ^ x.2.2.val % 9) : ℕ) : ZMod 144)

private def ev (t x : A) : ZMod 12 :=
  ((6 * t.1.val * x.1.val + 3 * t.2.1.val * x.2.1.val + 2 * t.2.2.val * x.2.2.val : ℕ) :
    ZMod 12)

private abbrev x1 : A :=
  (1, 0, 0)

private abbrev x2 : A :=
  (0, 1, 0)

private abbrev x3 : A :=
  (0, 0, 1)

private def fits (t : A) (d : ℕ) :=
  ∀ x : A, (enc x).val % d = 1 % d → ev t x = 0

private instance fitsDec (t d) : Decidable (fits t d) := by unfold fits; infer_instance

private def cond (t : A) : ℕ :=
  ([1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 36, 48, 72, 144].find? fun d ↦
        decide (fits t d)).getD
    0

private def even (t : A) :=
  ev t (1, 0, 3) = 0

private instance evenDec (t) : Decidable (even t) := by unfold even; infer_instance

private theorem enc_bij : ∀ u : ZMod 144, u.val.Coprime 144 ↔ ∃! x, enc x = u := by
  decide +kernel

private theorem enc_mul : ∀ x y, enc (x + y) = enc x * enc y := by decide +kernel

private theorem mods :
    ∀ x : A,
      (enc x).val % 16 = 15 ^ x.1.val * 3 ^ x.2.1.val % 16 ∧
        (enc x).val % 9 = 2 ^ x.2.2.val % 9 :=
  by decide +kernel

private theorem pair (t x y : A) : ev t (x + y) = ev t x + ev t y := by
  have a :
    ∀ a b c : ZMod 2,
      (6 * a.val * (b + c).val : ℕ) ≡ 6 * a.val * b.val + 6 * a.val * c.val [MOD 12] :=
    by decide
  have b :
    ∀ a b c : ZMod 4,
      (3 * a.val * (b + c).val : ℕ) ≡ 3 * a.val * b.val + 3 * a.val * c.val [MOD 12] :=
    by decide
  have c :
    ∀ a b c : ZMod 6,
      (2 * a.val * (b + c).val : ℕ) ≡ 2 * a.val * b.val + 2 * a.val * c.val [MOD 12] :=
    by decide
  unfold ev; push_cast; change _ = (((_ : ZMod 12) + _ + _) + (_ + _ + _));
  have aa := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (a t.1 x.1 y.1)
  have bb := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (b t.2.1 x.2.1 y.2.1)
  have cc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (c t.2.2 x.2.2 y.2.2)
  push_cast at aa bb cc; dsimp only [Prod.fst_add, Prod.snd_add];
  linear_combination aa + bb + cc

private def character (t : A) : A →+ ZMod 12
    where
  toFun := ev t
  map_zero' := by simp [ev]
  map_add' := pair t

private theorem generators (x : A) : x = x.1.val • x1 + x.2.1.val • x2 + x.2.2.val • x3 := by
  exact (by decide +kernel : ∀ x : A, x = x.1.val • x1 + x.2.1.val • x2 + x.2.2.val • x3) x

private theorem allChar (f : A →+ ZMod 12) : ∃! t, ∀ x, f x = ev t x := by
  have an (m : ℕ) (x : A) (h : m • x = 0) : m • f x = 0 := by rw [← map_nsmul, h, map_zero]
  have e1 := an 2 x1 (by decide); have e2 := an 4 x2 (by decide);
  have e3 := an 6 x3 (by decide)
  have pr :
    ∀ a b c : ZMod 12,
      2 • a = 0 → 4 • b = 0 → 6 • c = 0 → ∃! t : A, ev t x1 = a ∧ ev t x2 = b ∧ ev t x3 = c :=
    by decide +kernel
  obtain ⟨t, ⟨h1, h2, h3⟩, unique⟩ := pr _ _ _ e1 e2 e3; refine ⟨t, ?_, ?_⟩
  · intro x; change f x = character t x; have g1 : character t x1 = f x1 := h1;
    have g2 : character t x2 = f x2 := h2; have g3 : character t x3 = f x3 := h3
    conv_lhs => rw [generators x]; simp only [map_add, map_nsmul]
    conv_rhs => rw [generators x]; simp only [map_add, map_nsmul, g1, g2, g3]
  · intro y hy; exact unique y ⟨(hy _).symm, (hy _).symm, (hy _).symm⟩

private def admiss : Prop :=
  ∀ t : A, cond t ∣ 144 ∧ ∀ d ∈ (144 : ℕ).divisors, fits t d ↔ cond t ∣ d

private theorem conductor : admiss := by unfold admiss; decide +kernel

private def hist (e : Bool) (d : ℕ) :=
  (univ.filter fun t : A ↦ decide (even t) = e ∧ cond t = d).card

private def divs : Fin 15 → ℕ :=
  ![1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 36, 48, 72, 144]

private def evs : Fin 15 → ℕ :=
  ![1, 0, 0, 0, 0, 1, 2, 1, 2, 0, 1, 2, 2, 4, 8]

private def ods : Fin 15 → ℕ :=
  ![0, 0, 1, 1, 0, 1, 2, 0, 2, 0, 1, 2, 2, 4, 8]

private theorem cells : ∀ i, hist true (divs i) = evs i ∧ hist false (divs i) = ods i := by
  decide +kernel

private theorem disc :
    (∏ t ∈ univ.filter even, cond t) = 2 ^ 72 * 3 ^ 36 ∧
      (∏ t : A, cond t) = 2 ^ 144 * 3 ^ 72 :=
  by decide +kernel

/-- **Real and signed ray-character conductors modulo 144**

Write a unit $u$ as $(-1)^a3^b\bmod16$ and $2^c\bmod9$, with exponents modulo $2,4,6$.
For parameters $s,t,v$ modulo $2,4,6$ every character exponent modulo 12 has the form
$6sa+3tb+2vc$. It is even exactly when $s+v$ is even. Its conductor is the least
$d\mid144$ on whose reduction kernel it is trivial. For the divisors
$1,2,3,4,6,8,9,12,16,18,24,36,48,72,144$, the even counts are
$1,0,0,0,0,1,2,1,2,0,1,2,2,4,8$; the odd counts are
$0,0,1,1,0,1,2,0,2,0,1,2,2,4,8$. The products of the even conductors and of all
conductors are $2^{72}3^{36}$ and $2^{144}3^{72}$. The rational ray-class identification
and conductor–discriminant theorem interpret these as absolute discriminants of the real
cyclotomic subfield and the full cyclotomic field. Only the finite character calculation
is proved here.

Source: Henri Cohen and Peter Stevenhagen, [Computational class field theory](https://arxiv.org/pdf/0802.3843#page=5),
Example 2.6(1), p. 5, and (4.2), p. 11. The calculation at modulus 144 is a specialization. -/
public theorem parity_and_conductors_of_ray_characters_modulo_144 :
    let A := ZMod 2 × ZMod 4 × ZMod 6
    let E (x : ZMod 2 × ZMod 4 × ZMod 6) : ZMod 144 :=
      ((81 * (15 ^ x.1.val * 3 ^ x.2.1.val % 16) + 64 * (2 ^ x.2.2.val % 9) : ℕ) : ZMod 144)
    let V (t x : ZMod 2 × ZMod 4 × ZMod 6) : ZMod 12 :=
      ((6 * t.1.val * x.1.val + 3 * t.2.1.val * x.2.1.val + 2 * t.2.2.val * x.2.2.val : ℕ) :
        ZMod 12)
    let even (t : ZMod 2 × ZMod 4 × ZMod 6) := V t (1, 0, 3) = 0
    let D : Fin 15 → ℕ := ![1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 36, 48, 72, 144]
    (∀ u : ZMod 144, u.val.Coprime 144 ↔ ∃! x, E x = u) ∧
      (∀ x y : A, E (x + y) = E x * E y) ∧
        (∀ x : A,
            (E x).val % 16 = 15 ^ x.1.val * 3 ^ x.2.1.val % 16 ∧
              (E x).val % 9 = 2 ^ x.2.2.val % 9) ∧
          (∀ t x y : A, V t (x + y) = V t x + V t y) ∧
            (∀ f : A →+ ZMod 12, ∃! t, ∀ x, f x = V t x) ∧
              (∀ t : A, even t ↔ (t.1.val + t.2.2.val) % 2 = 0) ∧
                ∃ C : A → ℕ,
                  (∀ t,
                      C t ∣ 144 ∧
                        ∀ d ∈ (144 : ℕ).divisors,
                          (∀ x : A, (E x).val % d = 1 % d → V t x = 0) ↔ C t ∣ d) ∧
                    (∀ i : Fin 15,
                        (univ.filter (fun t : A ↦ even t ∧ C t = D i)).card =
                            ![1, 0, 0, 0, 0, 1, 2, 1, 2, 0, 1, 2, 2, 4, 8] i ∧
                          (univ.filter (fun t : A ↦ ¬even t ∧ C t = D i)).card =
                            ![0, 0, 1, 1, 0, 1, 2, 0, 2, 0, 1, 2, 2, 4, 8] i) ∧
                      (∏ t ∈ univ.filter even, C t) = 2 ^ 72 * 3 ^ 36 ∧
                        (∏ t : A, C t) = 2 ^ 144 * 3 ^ 72 := by
  intro a e v evn d
  refine ⟨enc_bij, enc_mul, mods, pair, allChar, ?_, cond, conductor, ?_, disc⟩
  · exact (by decide +kernel : ∀ t : A, even t ↔ (t.1.val + t.2.2.val) % 2 = 0)
  · intro i;
    change
      ((univ.filter fun t : A ↦ even t ∧ cond t = divs i).card = evs i ∧
        (univ.filter fun t : A ↦ ¬even t ∧ cond t = divs i).card = ods i);
    have h := cells i; simpa only [hist, decide_eq_true_eq, decide_eq_false_iff_not] using h

end MetaMathlibExt
