/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic

/-!
# Disappearing roots in a pure cubic power order at five
-/

namespace FiveCubicOrder
open Polynomial PadicInt Matrix Module
private instance fiveCubicPrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private abbrev R :=
  ℤ_[5]

private abbrev Z (n : ℕ) :=
  ZMod (5 ^ n)

private def g {A : Type*} [CommRing A] (x : A) : A :=
  x ^ 3 - 18 * x - 58

private def beta {A : Type*} [CommRing A] (x : A) : A :=
  3 * x + x ^ 2

private lemma poly {A : Type*} [CommRing A] (x : A) (h : x ^ 3 = 2) : g (beta x) = 0 := by
  dsimp [g, beta]; linear_combination (norm := ring) (x ^ 3 + 9 * x ^ 2 + 27 * x + 29) * h

private lemma char (x : R) : IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  change _ ↔ ¬x ∈ RingHom.ker PadicInt.toZMod
  rw [ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not.symm

private lemma existsRoot : ∃ r : R, r ^ 3 = 2 ∧ PadicInt.toZMod r = 3 := by
  let f : R[X] := X ^ 3 - 2; have ev (x : R) : aeval x f = x ^ 3 - 2 := by simp [f]
  have de : PadicInt.toZMod (aeval (3 : R) f.derivative) = 2 := by
    norm_num [f, derivative_sub, derivative_pow, map_ofNat]; decide
  have v : PadicInt.toZMod (aeval (3 : R) f) = 0 := by
    rw [ev, map_sub, map_pow, map_ofNat, map_ofNat]; decide
  have ed := PadicInt.isUnit_iff.mp ((char _).mpr (de.trans_ne (by decide)))
  have es := PadicInt.not_isUnit_iff.mp (fun u => (char _).mp u v)
  obtain ⟨r, h, _, _, _⟩ :=
    hensels_lemma
      (show ‖aeval (3 : R) f‖ < ‖aeval (3 : R) f.derivative‖ ^ 2 by rwa [ed, one_pow])
  rw [ev, sub_eq_zero] at h; refine ⟨r, h, ?_⟩; have red := congrArg PadicInt.toZMod h
  rw [map_pow, map_ofNat] at red
  exact (show ∀ x : ZMod 5, x ^ 3 = 2 → x = 3 by decide) _ red

private lemma defect (r : R) (h : r ^ 3 = 2) (red : PadicInt.toZMod r = 3) :
    ∃ u : Rˣ, 3 - r = 25 * u.val := by
  let q := 9 + 3 * r + r ^ 2
  have qu : IsUnit q := (char q).mpr (by
    simp only [q, map_add, map_mul, map_pow, map_ofNat, red]; decide)
  have e : (3 - r) * q = 25 := by dsimp [q]; linear_combination -h
  refine ⟨qu.unit⁻¹, ?_⟩; apply qu.mul_right_cancel
  change (3 - r) * q = 25 * (↑qu.unit⁻¹ : R) * q
  rw [e, mul_assoc, show (↑qu.unit⁻¹ : R) * q = 1 from qu.unit.inv_val, mul_one]

private noncomputable abbrev rd (k : ℕ) : R →+* Z k :=
  PadicInt.toZModPow k

private lemma countLarge (k : ℕ) (r : R) (h : r ^ 3 = 2) :
    (Nat.card { x : Z (k + 5) // g x = 0 }) = 1 := by
  let a := rd (k + 5) (beta r)
  have zero : g a = 0 := by
    simpa only [g, map_ofNat, map_sub, map_pow, map_mul, map_zero] using
      congrArg (rd (k + 5)) (poly r h)
  let d : Z (k + 5) →+* Z 5 := ZMod.castHom (pow_dvd_pow 5 (by omega)) _
  let e : Z (k + 5) →+* ZMod 5 := ZMod.castHom (dvd_pow_self _ (by omega)) _
  have needs (x : Z (k + 5)) (hx : g x = 0) : e x = 3 := by
    have hd : g (d x) = 0 := by
      simpa only [g, map_ofNat, map_sub, map_pow, map_mul, map_zero] using congrArg d hx
    let f : Z 5 →+* ZMod 5 := ZMod.castHom (dvd_pow_self _ (by decide)) _
    have small : ∀ v : Z 5, g v = 0 → f v = 3 := by decide +kernel
    have comp : f.comp d = e := Subsingleton.elim _ _
    exact (congrArg (fun z : Z (k + 5) →+* ZMod 5 => z x) comp).symm.trans (small _ hd)
  have unique (x : Z (k + 5)) (hx : g x = 0) : x = a := by
    let y := x ^ 2 + x * a + a ^ 2 - 18
    have yr : e y ≠ 0 := by
      simp only [y, map_sub, map_pow, map_add, map_mul, map_ofNat, needs x hx,
        needs a zero]
      decide
    have ny : ¬5 ∣ y.val := by
      intro H; obtain ⟨q, eq⟩ := H; apply yr
      rw [← ZMod.natCast_zmod_val y, map_natCast, eq, Nat.cast_mul]
      change (5 : ZMod 5) * _ = 0; rw [show (5 : ZMod 5) = 0 by decide, zero_mul]
    have unit : IsUnit y := by
      rw [← ZMod.natCast_zmod_val y]
      exact
        (ZMod.isUnit_iff_coprime ..).mpr
          (Nat.Coprime.pow_right _
            ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr ny).symm)
    have eq : (x - a) * y = 0 := by
      dsimp [y]; dsimp [g] at hx zero
      linear_combination hx - zero
    apply sub_eq_zero.mp; apply unit.mul_right_cancel; simpa using eq
  exact
    Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y => Subtype.ext ((unique _ x.property).trans (unique _ y.property).symm)⟩,
        ⟨⟨a, zero⟩⟩⟩

private lemma smallCounts :
    (fun i : Fin 4 => Nat.card { x : Z (i.val + 1) // g x = 0 }) = ![2, 6, 6, 26] := by
  funext i; fin_cases i <;> rw [Nat.card_eq_fintype_card] <;> decide +kernel

private abbrev O (r : R) :=
  QuadraticAlgebra R (-(r ^ 2)) (-r)

private def order (r d : R) : Subalgebra R (R × O r)
    where
  carrier := {x | d ∣ x.2.im}
  zero_mem' := dvd_zero _
  one_mem' := dvd_zero _
  add_mem' := fun hx hy => dvd_add hx hy
  mul_mem' := by
    intro x y hx hy; change d ∣ x.2.im at hx; change d ∣ y.2.im at hy
    change d ∣ x.2.re * y.2.im + x.2.im * y.2.re + (-r) * x.2.im * y.2.im
    exact dvd_add (dvd_add (hy.mul_left _) (hx.mul_right _)) (hy.mul_left _)
  algebraMap_mem' := fun _ => dvd_zero _

private lemma generated (r B C d : R)
    (H : IsUnit ((B - C) ^ 2 + r * d * (B - C) + r ^ 2 * d ^ 2)) :
    Algebra.adjoin R ({(B, (⟨C, d⟩ : O r))} : Set (R × O r)) = order r d := by
  let u : R × O r := (B, ⟨C, d⟩); let S := Algebra.adjoin R ({ u } : Set (R × O r))
  have um : u ∈ S := Algebra.self_mem_adjoin_singleton R _
  let D := (B - C) ^ 2 + r * d * (B - C) + r ^ 2 * d ^ 2; let e : R × O r := (1, 0)
  let l : R × O r := (0, 1)
  have point : D • e ∈ S := by
    have eq :
      D • e =
        u ^ 2 - (2 * C - r * d) • u +
          (C ^ 2 - r * C * d + r ^ 2 * d ^ 2) • (1 : R × O r) := by
      apply Prod.ext
      · change
          D * 1 = B ^ 2 - (2 * C - r * d) * B + (C ^ 2 - r * C * d + r ^ 2 * d ^ 2) * 1
        dsimp [D]; ring
      · apply QuadraticAlgebra.ext <;> simp [D, e, u, O, pow_two, Algebra.smul_def] <;>
          ring
    rw [eq]
    exact
      S.add_mem (S.sub_mem (S.pow_mem um 2) (S.smul_mem um _)) (S.smul_mem S.one_mem _)
  have em : e ∈ S := by
    have p := S.smul_mem point (↑H.unit⁻¹ : R)
    rwa [smul_smul, show (↑H.unit⁻¹ : R) * D = 1 from H.unit.inv_val, one_smul] at p
  have lm : l ∈ S := by
    have p := S.sub_mem S.one_mem em; convert p using 1
    ext <;> simp [e, l]
  have W : (0, (⟨0, d⟩ : O r)) ∈ S := by
    have p := S.sub_mem (S.sub_mem um (S.smul_mem em B)) (S.smul_mem lm C)
    convert p using 1; ext <;> simp [u, e, l, Algebra.smul_def]
  apply le_antisymm
  · apply Algebra.adjoin_le; intro x hx; rcases Set.mem_singleton_iff.mp hx with rfl
    exact dvd_refl d
  · intro x hx; obtain ⟨q, hq⟩ := hx
    have p :=
      S.add_mem (S.add_mem (S.smul_mem em x.1) (S.smul_mem lm x.2.re)) (S.smul_mem W q)
    convert p using 1; ext <;> simp [e, l, Algebra.smul_def, hq, mul_comm]

private lemma conductor (r d : R) (x : R × O r) :
    (∀ y : R × O r, x * y ∈ order r d) ↔ d ∣ x.2.re ∧ d ∣ x.2.im := by
  constructor
  · intro h; have e := h (0, (⟨0, 1⟩ : O r)); have q := h 1; rw [mul_one] at q
    change d ∣ x.2.im at q; change d ∣ x.2.re * 1 + x.2.im * 0 + (-r) * x.2.im * 1 at e
    simp only [mul_one, mul_zero, add_zero] at e
    exact ⟨(dvd_add_left (q.mul_left _)).mp e, q⟩
  · rintro ⟨a, b⟩ y
    change d ∣ x.2.re * y.2.im + x.2.im * y.2.re + (-r) * x.2.im * y.2.im
    exact dvd_add (dvd_add (a.mul_right _) (b.mul_right _)) ((b.mul_left _).mul_right _)

private lemma localOrders (r : R) (h : r ^ 3 = 2) (red : PadicInt.toZMod r = 3) :
    let α : R × O r := (r, ⟨0, 1⟩)
    Algebra.adjoin R ({ α } : Set (R × O r)) = ⊤ ∧
      Algebra.adjoin R ({beta α} : Set (R × O r)) = order r 25 ∧
        (∀ x : R × O r,
          (∀ y : R × O r, x * y ∈ Algebra.adjoin R ({beta α} : Set (R × O r))) ↔
            25 ∣ x.2.re ∧ 25 ∣ x.2.im) := by
  intro α
  have first := generated r r 0 1 ((char _).mpr (by
    simp only [sub_zero, mul_one, one_pow, map_add, map_mul, map_pow, red]; decide))
  have top : order r 1 = ⊤ := by apply top_unique; intro x _; exact one_dvd _
  have b : beta α = (beta r, (⟨-(r ^ 2), 3 - r⟩ : O r)) := by
    refine Prod.ext rfl ?_
    apply QuadraticAlgebra.ext <;>
      simp [α, beta, pow_two, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    ring
  have e :=
    generated r (beta r) (-(r ^ 2)) (3 - r)
      ((char _).mpr (by
        simp only [beta, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, red]; decide))
  obtain ⟨u, hu⟩ := defect r h red
  have S : order r (3 - r) = order r 25 := by
    ext x
    change (3 - r) ∣ x.2.im ↔ 25 ∣ x.2.im; rw [hu]; exact u.isUnit.mul_right_dvd
  have gen : Algebra.adjoin R ({beta α} : Set (R × O r)) = order r 25 := by rw [b, e, S]
  exact ⟨first.trans top, gen, fun x => gen ▸ conductor r 25 x⟩

private def powerOrder {A : Type*} [CommRing A] (b : A) (h : g b = 0) : Subalgebra ℤ A
    where
  carrier := {x | ∃ i j k : ℤ, x = (i : A) + j * b + k * b ^ 2}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  one_mem' := ⟨1, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨i, j, k, rfl⟩ ⟨u, v, w, rfl⟩
    exact ⟨i + u, j + v, k + w, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨i, j, k, rfl⟩ ⟨u, v, w, rfl⟩
    refine
      ⟨i * u + 58 * (j * w + k * v), i * v + j * u + 18 * (j * w + k * v) + 58 * k * w,
        i * w + j * v + k * u + 18 * k * w, ?_⟩
    push_cast; dsimp [g] at h
    linear_combination (norm := ring) ((j : A) * w + k * v + k * w * b) * h
  algebraMap_mem' := fun j => ⟨j, 0, 0, by simp⟩

private lemma cubicSpan {A : Type*} [CommRing A] (b : A) (h : g b = 0) :
    Algebra.adjoin ℤ { b } = powerOrder b h := by
  apply le_antisymm
  · apply Algebra.adjoin_le; intro x hx; rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨0, 1, 0, by simp⟩
  · rintro x ⟨i, j, k, rfl⟩; let S := Algebra.adjoin ℤ ({ b } : Set A)
    have bS : b ∈ S := Algebra.self_mem_adjoin_singleton ℤ _
    exact
      S.add_mem (S.add_mem (S.intCast_mem i) (S.mul_mem (S.intCast_mem j) bS))
        (S.mul_mem (S.intCast_mem k) (S.pow_mem bS 2))

private lemma globalIndex {A : Type*} [CommRing A] (a : A) (h : a ^ 3 = 2)
    (b : Basis (Fin 3) ℤ A) (bas : ∀ i, b i = (![1, a, a ^ 2] : Fin 3 → A) i) :
    Nat.card (A ⧸ (Algebra.adjoin ℤ ({beta a} : Set A)).toSubmodule) = 25 := by
  let F : A →+ ZMod 25 :=
    ((Int.castAddHom (ZMod 25)).comp <| (b.coord 1 - 3 • b.coord 2).toAddMonoidHom)
  have coords (i j k : ℤ) : F ((i : A) + j * a + k * a ^ 2) = (j - 3 * k : ℤ) := by
    have u : (i : A) + j * a + k * a ^ 2 = i • b 0 + j • b 1 + k • b 2 := by
      simp [bas, zsmul_eq_mul]
    rw [u]
    change
      ((b.coord 1 (i • b 0 + j • b 1 + k • b 2) -
              3 * b.coord 2 (i • b 0 + j • b 1 + k • b 2) :
            ℤ) :
          ZMod 25) =
        _
    simp only [map_add, map_smul, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
    norm_num
  have onto : Function.Surjective F := by
    intro x
    refine ⟨((0 : ℤ) : A) + (x.val : ℤ) * a + (0 : ℤ) * a ^ 2, ?_⟩; rw [coords]; simp
  have eq (i j k : ℤ) :
    (i : A) + j * beta a + k * (beta a) ^ 2 =
      ((i + 12 * k : ℤ) : A) + (3 * j + 2 * k : ℤ) * a + (j + 9 * k : ℤ) * a ^ 2 :=
    by dsimp [beta]; push_cast; linear_combination (norm := ring) ((k : A) * (6 + a)) * h
  have ker : F.ker = (Algebra.adjoin ℤ ({beta a} : Set A)).toSubmodule.toAddSubgroup := by
    ext x; rw [cubicSpan _ (poly a h)]
    change F x = 0 ↔ ∃ i j k : ℤ, x = (i : A) + j * beta a + k * (beta a) ^ 2; constructor
    · intro z; let v := b.repr x
      have rep : x = (v 0 : A) + (v 1 : A) * a + (v 2 : A) * a ^ 2 := by
        have e := b.sum_repr x
        simpa [Fin.sum_univ_three, bas, zsmul_eq_mul, v] using e.symm
      rw [rep, coords, ZMod.intCast_zmod_eq_zero_iff_dvd] at z; obtain ⟨w, hw⟩ := z
      refine ⟨v 0 + 12 * w, v 2 + 9 * w, -w, ?_⟩; rw [eq, rep]
      have c : 3 * (v 2 + 9 * w) + 2 * (-w) = v 1 := by
        change v 1 - 3 * v 2 = 25 * w at hw; omega
      rw [c]; push_cast; ring
    · rintro ⟨i, j, k, rfl⟩; rw [eq, coords, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨-k, by push_cast; ring⟩
  change
    Nat.card (A ⧸ (Algebra.adjoin ℤ ({beta a} : Set A)).toSubmodule.toAddSubgroup) = 25
  rw [← ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective F onto).toEquiv,
    Nat.card_zmod]

private lemma quadDisc (r : R) (red : PadicInt.toZMod r = 3) :
    (2 * (-r ^ 2) - r * (3 - r)) ^ 2 -
          4 * ((-r ^ 2) ^ 2 - r * (-r ^ 2) * (3 - r) + r ^ 2 * (3 - r) ^ 2) =
        (-3 * r ^ 2) * (3 - r) ^ 2 ∧
      ¬IsSquare (PadicInt.toZMod (-3 * r ^ 2)) := by
  constructor
  · ring
  · rw [map_mul, map_neg, map_ofNat, map_pow, red]; decide +kernel

/-- **The five-power roots of a nonmaximal cubic generator.**
Let the cube root of two generate its power integral basis, as in the
exercise, and replace it by its square plus three times itself. The new
order has index 25 and its cubic polynomial is $X^3-18X-58$, with
discriminant $-108\cdot25^2$.

Use the five-adic root $r$ of $r^3=2$ reducing to three. In the product of
the five-adic integers and the quadratic algebra with equation
$w^2+rw+r^2=0$, the original generator is $(r,w)$. Its algebra is the whole
product; the quadratic residue polynomial is irreducible. The new generator
has second coordinate $-r^2+(3-r)w$. Here $3-r$ is 25 times a unit. Thus
the new order restricts the coefficient of $w$ to multiples of 25; its
conductor restricts both quadratic coordinates to multiples of 25 and
places no restriction on the linear component. The quadratic discriminant
has valuation four and nonsquare unit part. Modulo successive positive
powers of five the polynomial has two, six, six and twenty-six roots,
then exactly one at every exponent from five onward.

Source: Robert B. Ash, [*A Course in Algebraic Number Theory*](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter4.pdf#page=9),
§4.3, problem 3, p. 9, with the author's solution on p. 6 of the solutions (not read; unverified).
The exercise asks for the factorization of five in the maximal order. The
nonmaximal order, conductor and root counts are deductions. -/
public theorem spurious_five_power_roots_in_an_index_twenty_five_cubic_order :
    let _fiveCubicRationalPrime : Fact (Nat.Prime 5) := ⟨by decide⟩
    (∀ (A : Type) [CommRing A] (a : A),
        a ^ 3 = 2 →
          ∀ b : Basis (Fin 3) ℤ A,
            (∀ i, b i = (![1, a, a ^ 2] : Fin 3 → A) i) →
              let x := 3 * a + a ^ 2
              x ^ 3 - 18 * x - 58 = 0 ∧
                Nat.card (A ⧸ (Algebra.adjoin ℤ ({ x } : Set A)).toSubmodule) = 25) ∧
      (-4 * (-18 : ℤ) ^ 3 - 27 * (-58 : ℤ) ^ 2 = -108 * 25 ^ 2) ∧
        (∃ r : ℤ_[5],
            r ^ 3 = 2 ∧
              PadicInt.toZMod r = 3 ∧
                (∃ u : ℤ_[5]ˣ, 3 - r = 25 * u.val) ∧
                  (∀ z : ZMod 5, z ^ 2 + 3 * z + 4 ≠ 0) ∧
                    (2 * (-r ^ 2) - r * (3 - r)) ^ 2 -
                          4 *
                            ((-r ^ 2) ^ 2 - r * (-r ^ 2) * (3 - r) +
                              r ^ 2 * (3 - r) ^ 2) =
                        (-3 * r ^ 2) * (3 - r) ^ 2 ∧
                      ¬IsSquare (PadicInt.toZMod (-3 * r ^ 2)) ∧
                        let T := QuadraticAlgebra ℤ_[5] (-(r ^ 2)) (-r)
                        let α : ℤ_[5] × T := (r, ⟨0, 1⟩)
                        let S := Algebra.adjoin ℤ_[5] ({3 * α + α ^ 2} : Set (ℤ_[5] × T))
                        Algebra.adjoin ℤ_[5] ({ α } : Set (ℤ_[5] × T)) = ⊤ ∧
                          (∀ x : ℤ_[5] × T, x ∈ S ↔ 25 ∣ x.2.im) ∧
                            (∀ x : ℤ_[5] × T,
                              (∀ y, x * y ∈ S) ↔ 25 ∣ x.2.re ∧ 25 ∣ x.2.im)) ∧
          (∀ i : Fin 4,
              Nat.card { x : ZMod (5 ^ (i.val + 1)) // x ^ 3 - 18 * x - 58 = 0 } =
                (![2, 6, 6, 26] : Fin 4 → ℕ) i) ∧
            (∀ k : ℕ,
              Nat.card { x : ZMod (5 ^ (k + 5)) // x ^ 3 - 18 * x - 58 = 0 } = 1) := by
  intro _fiveCubicRationalPrime; obtain ⟨r, h, red⟩ := existsRoot
  obtain ⟨f, g', c⟩ := localOrders r h red; obtain ⟨d, n⟩ := quadDisc r red
  refine
    ⟨fun A _ a ha b hb => ⟨poly a ha, globalIndex a ha b hb⟩, by decide,
      ⟨r, h, red, defect r h red, by decide, d, n, f, ?_, c⟩, fun i =>
      congrFun smallCounts i, fun k => countLarge k r h⟩
  intro x; change x ∈ Algebra.adjoin R ({beta (r, (⟨0, 1⟩ : O r))} : Set (R × O r)) ↔ _
  rw [g']; rfl


end FiveCubicOrder
