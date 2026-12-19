/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# The two critical fibers of a seven-adic cubic

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 7, Exercise 7-4(b).
-/

namespace PadicInt
open Polynomial
private instance sevenCubicPrime : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private abbrev R :=
  ℤ_[7]

private noncomputable abbrev π : R →+* ZMod 7 :=
  PadicInt.toZMod

private abbrev val {S : Type*} [CommRing S] (x : S) :=
  5 * x ^ 3 - 7 * x ^ 2 + 3 * x + 6

private abbrev D (a : ZMod 7) :=
  { x : R // π x = a }

private lemma nz (x : R) : π x ≠ 0 ↔ IsUnit x := by
  change ¬x ∈ RingHom.ker π ↔ _
  rw [ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not

private lemma close (x y : R) : ‖x - y‖ < 1 ↔ π x = π y := by
  rw [← not_isUnit_iff, ← nz, not_ne_iff, map_sub, sub_eq_zero]

private lemma hensel (f : R[X]) (a : R) (eq : π (f.eval a) = 0)
    (ne : π (f.derivative.eval a) ≠ 0) : ∃! x : R, f.eval x = 0 ∧ π x = π a := by
  have hn := isUnit_iff.mp ((nz _).mp ne)
  have he : ‖f.eval a‖ < 1 := by simpa using (close (f.eval a) 0).mpr (by simpa using eq)
  have h : ‖aeval a f‖ < ‖aeval a f.derivative‖ ^ 2 := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, hn, one_pow] using he
  obtain ⟨x, hx, hd, _, un⟩ := hensels_lemma h
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, hn] at hx hd un
  exact ⟨x, ⟨hx, (close ..).mp hd⟩, fun y hy => un y hy.1 ((close ..).mpr hy.2)⟩

private lemma fold (B : R) :
    ∃ E : D 0 ≃ D 0,
      (∀ h, ∃ s : R, π s = 1 ∧ s ^ 2 = 1 + B * h.val ∧ (E h).val = h.val * s) ∧
        ∀ h, (E h).val ^ 2 = h.val ^ 2 + B * h.val ^ 3 := by
  classical
  have sq (h : D 0) : ∃! s : R, s ^ 2 = 1 + B * h.val ∧ π s = 1 := by
    let f := X ^ 2 - C (1 + B * h.val)
    have ev (s : R) : f.eval s = s ^ 2 - (1 + B * h.val) := by simp [f]
    have H :=
      hensel f 1 (by rw [ev]; simp [h.property])
        (by norm_num [f, derivative_sub, derivative_X_pow, map_ofNat]; decide)
    simpa only [ev, map_one, sub_eq_zero] using H
  let s (h : D 0) := (sq h).choose; have sp (h : D 0) := (sq h).choose_spec.1
  let F (h : D 0) : D 0 := ⟨h.val * s h, by rw [map_mul, h.property, zero_mul]⟩
  have cu (z : D 0) : ∃! y : R, y ^ 3 - y = B * z.val ∧ π y = 1 := by
    let f : R[X] := X ^ 3 - X - C (B * z.val)
    have ev (s : R) : f.eval s = s ^ 3 - s - B * z.val := by simp [f]
    have H :=
      hensel f 1 (by rw [ev]; simp [z.property])
        (by norm_num [f, derivative_sub, derivative_X_pow, map_ofNat]; decide)
    simpa only [ev, map_one, sub_eq_zero] using H
  have inj : Function.Injective F := by
    intro h t e
    have es (a : D 0) : (s a) ^ 3 - s a = B * (F a).val := by
      change _ = B * (a.val * s a); linear_combination (s a) * (sp a).1
    have ss :=
      (cu (F t)).unique
        (show (s h) ^ 3 - s h = B * (F t).val ∧ π (s h) = 1 from ⟨e ▸ es h, (sp h).2⟩)
        ⟨es t, (sp t).2⟩
    have n : s t ≠ 0 := ((nz _).mp (by rw [(sp t).2]; decide)).ne_zero; apply Subtype.ext
    have eq := congrArg Subtype.val e; change h.val * s h = t.val * s t at eq
    rw [ss] at eq; exact mul_right_cancel₀ n eq
  have sur : Function.Surjective F := by
    intro z; obtain ⟨y, ⟨eq, one⟩, _⟩ := cu z
    let u := ((nz _).mp (by rw [one]; decide)).unit
    let h : D 0 := ⟨z.val * u.inv, by rw [map_mul, z.property, zero_mul]⟩
    have mul : h.val * y = z.val := by
      change z.val * u.inv * u.val = _
      rw [mul_assoc, u.inv_val, mul_one]
    have rel : y ^ 2 = 1 + B * h.val := by
      apply mul_right_cancel₀ u.ne_zero
      change y ^ 2 * y = (1 + B * h.val) * y; rw [← mul] at eq; linear_combination eq
    have hy := (sq h).unique ((sq h).choose_spec.1) ⟨rel, one⟩
    exact ⟨h, Subtype.ext (by change h.val * s h = z.val; rw [show s h = y from hy, mul])⟩
  refine ⟨Equiv.ofBijective F ⟨inj, sur⟩, fun h => ⟨s h, (sp h).2, (sp h).1, rfl⟩, ?_⟩
  intro h; change (h.val * s h) ^ 2 = _; rw [mul_pow, (sp h).1]; ring

private lemma simple (r : ZMod 7) (der : 15 * r ^ 2 - 14 * r + 3 ≠ 0) :
    ∃ E : D r ≃ D (val r), ∀ x, (E x).val = val x.val := by
  classical
  have reduce (x : R) : π (val x) = val (π x) := by simp [val, map_ofNat]
  let F (x : D r) : D (val r) := ⟨val x.val, by rw [reduce, x.property]⟩
  have sol (y : D (val r)) : ∃! x : R, val x = y.val ∧ π x = r := by
    let f : R[X] := 5 * X ^ 3 - 7 * X ^ 2 + 3 * X + 6 - C y.val; let a : R := r.val
    have ar : π a = r := (map_natCast π _).trans (ZMod.natCast_zmod_val r)
    have ev (x : R) : f.eval x = val x - y.val := by simp [f, val, eval_ofNat]
    have H :=
      hensel f a (by rw [ev, map_sub, reduce, ar, y.property, sub_self])
        (by
          convert der using 1
          simp [f, derivative_sub, derivative_add, derivative_mul, eval_ofNat, map_ofNat,
            ar]
          ring)
    simpa only [ev, sub_eq_zero, ar] using H
  refine
    ⟨Equiv.ofBijective F
        ⟨fun x w e =>
          Subtype.ext
            ((sol (F x)).unique ⟨rfl, x.property⟩
              ⟨(congrArg Subtype.val e).symm, w.property⟩),
          ?_⟩,
      fun _ => rfl⟩
  intro y; obtain ⟨v, ⟨e, r⟩, _⟩ := sol y; exact ⟨⟨v, r⟩, Subtype.ext e⟩

open Classical in
private lemma branch (c A B : R) (an : A ≠ 0) (cv : 15 * c ^ 2 - 14 * c + 3 = 0)
    (aC : 15 * c - 7 = A) (ab : A * B = 5) :
    ∃ E : D (π c) ≃ D 0,
      (∀ x,
          ∃ s : R, π s = 1 ∧ s ^ 2 = 1 + B * (x.val - c) ∧ (E x).val = (x.val - c) * s) ∧
        (∀ x, val x.val = val c + A * (E x).val ^ 2) ∧
          ∀ t : R,
            Nat.card { x : D (π c) // val x.val = t } =
              if t = val c then 1
              else if ∃ y : D 0, t - val c = A * y.val ^ 2 then 2 else 0 := by
  classical
  let tr : D (π c) ≃ D 0 :=
    { toFun := fun x => ⟨x.val - c, by rw [map_sub, x.property, sub_self]⟩,
      invFun := fun y => ⟨y.val + c, by rw [map_add, y.property, zero_add]⟩,
      left_inv := fun x => Subtype.ext (sub_add_cancel ..),
      right_inv := fun y => Subtype.ext (add_sub_cancel_right ..) }
  obtain ⟨F, roots, sq⟩ := fold B; let E := tr.trans F
  have eq (x : D (π c)) : val x.val = val c + A * (E x).val ^ 2 := by
    change val x.val = val c + A * (F (tr x)).val ^ 2; rw [sq]
    change val x.val = val c + A * ((x.val - c) ^ 2 + B * (x.val - c) ^ 3); dsimp [val]
    linear_combination (x.val - c) * cv + (x.val - c) ^ 2 * aC - (x.val - c) ^ 3 * ab
  refine ⟨E, fun x => roots (tr x), eq, ?_⟩; intro t
  let T := { y : D 0 // t - val c = A * y.val ^ 2 }
  have matchVal (x : D (π c)) : val x.val = t ↔ t - val c = A * ((E x).val) ^ 2 := by
    constructor
    · intro h; exact sub_eq_iff_eq_add'.mpr (h.symm.trans (eq x))
    · intro h; exact (eq x).trans (sub_eq_iff_eq_add'.mp h).symm
  let equiv : { x : D (π c) // val x.val = t } ≃ T :=
    Equiv.subtypeEquiv (α := D (π c)) (β := D 0) (p := fun x : D (π c) => val x.val = t)
      (q := fun y : D 0 => t - val c = A * y.val ^ 2) E matchVal
  rw [Nat.card_congr equiv]; by_cases z : t = val c
  · rw [ite_eq_left z]; let y₀ : T := ⟨⟨0, map_zero _⟩, by simp [z]⟩
    have uniq (y : T) : y = y₀ := by
      apply Subtype.ext; apply Subtype.ext
      have hh : A * y.val.val ^ 2 = 0 := y.property.symm.trans (sub_eq_zero.mpr z)
      by_contra n; exact pow_ne_zero 2 n ((mul_eq_zero.mp hh).resolve_left an)
    let _sevenCubicUniqueZero : Unique T := ⟨⟨y₀⟩, uniq⟩; exact Nat.card_unique
  · rw [ite_eq_right z]; split_ifs with has
    · obtain ⟨y, hy⟩ := has; let g (b : Bool) : R := if b then y.val else -y.val
      have yn : y.val ≠ 0 := by
        intro zero
        rw [zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_eq_zero] at hy; exact z hy
      have neq : y.val ≠ -y.val := by
        intro e; apply yn
        exact
          (mul_eq_zero.mp (show (2 : R) * y.val = 0 by linear_combination e)).resolve_left
            (by norm_num)
      let h (b : Bool) : T :=
        ⟨⟨g b, by cases b <;> simp [g, y.property]⟩, by cases b <;> simp [g, hy]⟩
      have bi : Function.Bijective h := by
        constructor
        · rintro ⟨⟩ ⟨⟩ e <;>
            first
            | rfl
            | have eq := congrArg (fun q : T => q.val.val) e; exact (neq eq).elim
            | have eq := congrArg (fun q : T => q.val.val) e; exact (neq eq.symm).elim
        · intro u; have same := mul_left_cancel₀ an (u.property.symm.trans hy)
          rcases eq_or_eq_neg_of_sq_eq_sq _ _ same with p | p
          · exact ⟨true, Subtype.ext (Subtype.ext p.symm)⟩
          · exact ⟨false, Subtype.ext (Subtype.ext p.symm)⟩
      rw [Nat.card_congr (Equiv.ofBijective h bi).symm]; simp
    · let _sevenCubicNoCriticalRoot : IsEmpty T := ⟨fun y => has ⟨_, y.property⟩⟩
      exact Nat.card_of_isEmpty

open Classical in
private lemma centers :
    ∃ c d : R,
      3 * c = 1 ∧
        5 * d = 3 ∧
          π c = 5 ∧
            π d = 2 ∧
              27 * val c = 173 ∧
                25 * val d = 159 ∧
                  ∀ b : Bool,
                    let x := if b then c else d
                    let A : R := if b then -2 else 2
                    ∃ B : R,
                      A * B = 5 ∧
                        ∃ E : D (π x) ≃ D 0,
                          (∀ y,
                              ∃ s : R,
                                π s = 1 ∧
                                  s ^ 2 = 1 + B * (y.val - x) ∧
                                    (E y).val = (y.val - x) * s) ∧
                            (∀ y, val y.val = val x + A * (E y).val ^ 2) ∧
                              ∀ t : R,
                                Nat.card { y : D (π x) // val y.val = t } =
                                  if t = val x then 1
                                  else
                                    if ∃ v : D 0, t - val x = A * v.val ^ 2 then 2
                                    else 0 := by
  classical
  have U {n : ℕ} (h : Nat.Coprime 7 n) : IsUnit (n : R) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr h)
  let u := (U (n := 3) (by decide)).unit; let v := (U (n := 5) (by decide)).unit
  let c := u.inv; let d := 3 * v.inv
  have ca : 3 * c = 1 := u.val_inv
  have da : 5 * d = 3 := by
    change 5 * (3 * v.inv) = 3
    have e : 5 * v.inv = 1 := v.val_inv; linear_combination 3 * e
  have rc : π c = 5 := by
    have eq := congrArg π ca
    rw [map_mul, map_ofNat, map_one] at eq; revert eq; generalize π c = a
    decide +revert +kernel
  have rd : π d = 2 := by
    have eq := congrArg π da
    rw [map_mul, map_ofNat, map_ofNat] at eq; revert eq; generalize π d = a
    decide +revert +kernel
  refine ⟨c, d, ca, da, rc, rd, ?_, ?_, ?_⟩
  · dsimp [val]; linear_combination (45 * c ^ 2 - 48 * c + 11) * ca
  · dsimp [val]; linear_combination (25 * d ^ 2 - 20 * d + 3) * da
  · intro b x A
    have au : IsUnit A := by
      have two : IsUnit (2 : R) := U (n := 2) (by decide)
      cases b <;>
        simpa only [A, ite_true, ite_false, Bool.false_eq_true, IsUnit.neg_iff] using two
    let B := 5 * au.unit.inv
    have ab : A * B = 5 := by
      change A * (5 * au.unit.inv) = 5
      have one : A * au.unit.inv = 1 := au.unit.val_inv; linear_combination 5 * one
    refine ⟨B, ab, branch x A B au.ne_zero ?_ ?_ ab⟩ <;> cases b <;> dsimp [x, A]
    · linear_combination (3 * d - 1) * da
    · linear_combination (5 * c - 3) * ca
    · linear_combination 3 * da
    · linear_combination 5 * ca

private lemma atZero : ∃! x : R, val x = 0 ∧ PadicInt.toZModPow 4 x = 379 := by
  classical
  obtain ⟨E, eq⟩ := simple 1 (by decide)
  let y : D (val (1 : ZMod 7)) := ⟨0, by rw [map_zero]; decide +kernel⟩; let x := E.symm y
  have r : val x.val = 0 :=
    (eq x).symm.trans (congrArg Subtype.val (E.apply_symm_apply y))
  have un (t : R) (root : val t = 0) : t = x.val := by
    have rc : π t = 1 :=
      (show ∀ a : ZMod 7, val a = 0 → a = 1 by decide +kernel) _
        (by simpa [val, map_ofNat] using congrArg π root)
    let z : D 1 := ⟨t, rc⟩
    apply
      congrArg Subtype.val
        (E.injective
          (Subtype.ext
            (show (E z).val = (E x).val from
              (eq z).trans (root.trans ((eq x).trans r).symm))))
  let a : R := 379; let M := PadicInt.toZModPow (p := 7) 4
  let u := 5 * (x.val ^ 2 + x.val * a + a ^ 2) - 7 * (x.val + a) + 3
  have unit : IsUnit u :=
    (nz _).mp
      (by
        change π (5 * (x.val ^ 2 + x.val * a + a ^ 2) - 7 * (x.val + a) + 3) ≠ 0
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, x.property, a]
        decide +kernel)
  have eq₀ : (x.val - a) * u = -val a := by dsimp [u, val]; linear_combination r
  have res : M x.val = 379 := by
    have non := congrArg M eq₀
    rw [map_mul, map_sub, map_neg,
      show M (val a) = 0 by
        simp only [val, a, map_add, map_sub, map_mul, map_pow, map_ofNat]; decide +kernel,
      neg_zero] at non
    have z :=
      (unit.map M).mul_left_inj.mp
        (show (M x.val - M a) * M u = 0 * M u by rw [non, zero_mul])
    rw [sub_eq_zero] at z; exact z.trans (map_ofNat M 379)
  exact ⟨x.val, ⟨r, res⟩, fun t ht => un t ht.1⟩

open Classical in
/-- **All fibers of a cubic over the seven-adic integers.**
For $f(x)=5x^3-7x^2+3x+6$, five residue discs map
bijectively to the target discs with residues zero, two, three, five and six. In each of
the other two source discs there is a bijective change of variable taking the cubic to its
critical value plus a unit times a square. The two critical centers are one third and
three fifths; the quadratic coefficients are minus two and two, respectively. Such a disc
contributes one point at its critical value, two for an allowed nonzero square difference,
and none otherwise. Contributions from different source discs are counted separately.
The zero fiber consists of a single root congruent to 379 modulo 2401.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Exercise 7-4(b), p. 134, solution p. 157. The exercise asks for the root near one
and a finite approximation; the classification for all target values is derived here. -/
public theorem seven_adic_cubic_critical_value_fibers :
    let _sevenCubicRationalPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
    let π : ℤ_[7] →+* ZMod 7 := PadicInt.toZMod
    let f (x : ℤ_[7]) := 5 * x ^ 3 - 7 * x ^ 2 + 3 * x + 6
    let g (x : ZMod 7) := 5 * x ^ 3 - 7 * x ^ 2 + 3 * x + 6
    let D (b : ZMod 7) := { x : ℤ_[7] // π x = b }
    ((∀ b : ZMod 7, b ≠ 2 → b ≠ 5 → ∃ E : D b ≃ D (g b), ∀ x, (E x).val = f x.val) ∧
        (∀ t : ZMod 7,
          (∃ b : ZMod 7, b ≠ 2 ∧ b ≠ 5 ∧ g b = t) ↔
            t = 0 ∨ t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 6)) ∧
      (∃ c d : ℤ_[7],
          3 * c = 1 ∧
            5 * d = 3 ∧
              π c = 5 ∧
                π d = 2 ∧
                  27 * f c = 173 ∧
                    25 * f d = 159 ∧
                      ∀ b : Bool,
                        let x := if b then c else d
                        let A : ℤ_[7] := if b then -2 else 2
                        ∃ B : ℤ_[7],
                          A * B = 5 ∧
                            ∃ E : D (π x) ≃ D 0,
                              (∀ y,
                                  ∃ s : ℤ_[7],
                                    π s = 1 ∧
                                      s ^ 2 = 1 + B * (y.val - x) ∧
                                        (E y).val = (y.val - x) * s) ∧
                                (∀ y, f y.val = f x + A * (E y).val ^ 2) ∧
                                  ∀ t : ℤ_[7],
                                    Nat.card { y : D (π x) // f y.val = t } =
                                      if t = f x then 1
                                      else
                                        if ∃ v : D 0, t - f x = A * v.val ^ 2 then 2
                                        else 0) ∧
        ∃ x : ℤ_[7], f x = 0 ∧ PadicInt.toZModPow 4 x = 379 ∧ ∀ z, f z = 0 → z = x := by
  intro _sevenCubicRationalPrime π f g D
  refine
    ⟨⟨fun b h j =>
        simple b
          ((show ∀ u : ZMod 7, u ≠ 2 → u ≠ 5 → 15 * u ^ 2 - 14 * u + 3 ≠ 0 by
              decide +kernel)
            b h j),
        by decide +kernel⟩,
      centers, ?_⟩
  obtain ⟨x, ⟨root, res⟩, _⟩ := atZero; refine ⟨x, root, res, ?_⟩; intro z hz
  have one (a : ℤ_[7]) (h : f a = 0) : π a = 1 :=
    (show ∀ b : ZMod 7, g b = 0 → b = 1 by decide +kernel) _
      (by
        simpa only [f, g, map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero] using
          congrArg π h)
  obtain ⟨E, e⟩ := simple 1 (by decide); let u : D 1 := ⟨z, one z hz⟩
  let v : D 1 := ⟨x, one x root⟩
  exact
    congrArg Subtype.val
      (E.injective (Subtype.ext ((e u).trans (hz.trans (root.symm.trans (e v).symm)))))


end PadicInt
