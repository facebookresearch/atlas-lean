/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic

/-!
# The strict coordinate from the sparse ternary Lubin–Tate series to the multiplicative law

## References

* J. S. Milne, *Class Field Theory*, I, Examples 2.10 and 2.13 and Corollary 2.16.
-/
namespace PowerSeries
local instance sparseTernaryPrime : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev R :=
  ℤ_[3]

private noncomputable def half : R :=
  ((PadicInt.isUnit_iff.mpr
          (show ‖(2 : R)‖ = 1 from
            PadicInt.norm_natCast_eq_one_iff.mpr
              (by decide : Nat.Coprime 3 2))).unit⁻¹).val

private lemma halfEq : (2 : R) * half = 1 := by unfold half; exact Units.val_inv _

private noncomputable abbrev rootSeries :=
  binomialSeries R half

private lemma rootsq : rootSeries ^ 2 = 1 + X := by
  have h : half + half = 1 := by linear_combination halfEq
  rw [pow_two, ← binomialSeries_add, h, show (1 : R) = ((1 : ℕ) : R) from rfl,
    binomialSeries_nat, pow_one]

private noncomputable abbrev ev {σ : Type*} (t : MvPowerSeries σ R)
    (e : MvPowerSeries.constantCoeff t = 0) :=
  substAlgHom (R := R) (HasSubst.of_constantCoeff_zero e)

private lemma evalcc {σ : Type*} (t : MvPowerSeries σ R)
    (e : MvPowerSeries.constantCoeff t = 0) (f : PowerSeries R) :
    MvPowerSeries.constantCoeff (ev t e f) = constantCoeff f := by
  rw [ev, coe_substAlgHom, constantCoeff_subst (HasSubst.of_constantCoeff_zero e)]
  simp only [map_pow, e, zero_pow_eq, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_single _ 0 (fun b hb => by simp [hb])]; simp

private noncomputable abbrev B {σ : Type*} :=
  MvPowerSeries σ R

private noncomputable def sqr {σ : Type*} (t : B (σ := σ))
    (ht : MvPowerSeries.constantCoeff t = 0) :=
  ev t ht rootSeries

private lemma sqrt_props {σ : Type*} (t : B (σ := σ))
    (ht : MvPowerSeries.constantCoeff t = 0) :
    (sqr t ht) ^ 2 = 1 + t ∧ MvPowerSeries.constantCoeff (sqr t ht) = 1 := by
  constructor
  · change (ev t ht rootSeries) ^ 2 = _
    rw [← map_pow, rootsq, map_add, map_one, substAlgHom_X]
  · rw [sqr, evalcc, binomialSeries_constantCoeff]

private lemma sqrt_unique {σ : Type*} {x y : B (σ := σ)}
    (hx : MvPowerSeries.constantCoeff x = 1) (hy : MvPowerSeries.constantCoeff y = 1)
    (eq : x ^ 2 = y ^ 2) : x = y := by
  have u : IsUnit (x + y) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr
      (by
        rw [map_add, hx, hy, one_add_one_eq_two]
        exact IsUnit.of_mul_eq_one half halfEq)
  exact
    sub_eq_zero.mp
      (u.mul_left_inj.mp
        (by rw [zero_mul]; linear_combination eq : (x - y) * (x + y) = 0 * (x + y)))

private noncomputable abbrev SRoot {σ : Type*} (x : B (σ := σ))
    (hx : MvPowerSeries.constantCoeff x = 0) :=
  sqr ((MvPowerSeries.C half * x) ^ 2) (by simp [hx])

private noncomputable abbrev posS {σ : Type*} (x : B (σ := σ))
    (hx : MvPowerSeries.constantCoeff x = 0) :=
  MvPowerSeries.C half * x + SRoot x hx

private noncomputable abbrev negS {σ : Type*} (x : B (σ := σ))
    (hx : MvPowerSeries.constantCoeff x = 0) :=
  SRoot x hx - MvPowerSeries.C half * x

private lemma pm {σ : Type*} (x : B (σ := σ)) (hx : MvPowerSeries.constantCoeff x = 0) :
    posS x hx * negS x hx = 1 ∧
      posS x hx - negS x hx = x ∧
        MvPowerSeries.constantCoeff (posS x hx) = 1 ∧
          MvPowerSeries.constantCoeff (negS x hx) = 1 := by
  have h := sqrt_props ((MvPowerSeries.C half * x) ^ 2) (by simp [hx])
  have h2 : 2 * (MvPowerSeries.C half : B (σ := σ)) = 1 := by
    simpa [map_ofNat] using congrArg (MvPowerSeries.C (σ := σ)) halfEq
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [posS, negS, SRoot]; linear_combination h.1
  · dsimp only [posS, negS]; linear_combination x * h2
  · simp [posS, SRoot, h.2, hx]
  · simp [negS, SRoot, h.2, hx]

private lemma recover {σ : Type*} (P N : B (σ := σ))
    (ep : MvPowerSeries.constantCoeff P = 1) (en : MvPowerSeries.constantCoeff N = 1)
    (pn : P * N = 1) : posS (P - N) (by simp [ep, en]) = P := by
  let x := P - N; have hx : MvPowerSeries.constantCoeff x = 0 := by simp [x, ep, en]
  have h2 : 2 * (MvPowerSeries.C half : B (σ := σ)) = 1 := by
    simpa [map_ofNat] using congrArg (MvPowerSeries.C (σ := σ)) halfEq
  have z : SRoot x hx = MvPowerSeries.C half * (P + N) := by
    apply sqrt_unique (sqrt_props _ _).2
    · simp [ep, en]; linear_combination halfEq
    · rw [(sqrt_props _ _).1]; dsimp only [x]
      linear_combination
        -(MvPowerSeries.C half * 2) ^ 2 * pn - (2 * MvPowerSeries.C half + 1) * h2
  change MvPowerSeries.C half * x + SRoot x hx = P; rw [z]; dsimp only [x]
  linear_combination P * h2

private noncomputable abbrev hSeries : PowerSeries R :=
  X * posS X (show constantCoeff (X : PowerSeries R) = 0 from constantCoeff_X)

private noncomputable abbrev kSeries : PowerSeries R :=
  X * binomialSeries R (-half)

private lemma negativeInv : rootSeries * binomialSeries R (-half) = 1 := by
  rw [← binomialSeries_add, add_neg_cancel, binomialSeries_zero]

private lemma heval {σ : Type*} (x : B (σ := σ))
    (hx : MvPowerSeries.constantCoeff x = 0) : ev x hx hSeries = x * posS x hx := by
  rw [hSeries, map_mul, substAlgHom_X]; congr 1
  have cc (f : PowerSeries R) := evalcc x hx f
  change ev x hx (C half * X + SRoot X _) = _
  rw [map_add, map_mul, substAlgHom_X,
    show ev x hx (C half) = MvPowerSeries.C half from (ev x hx).commutes half]
  congr 1; apply sqrt_unique
  · rw [cc]; exact (sqrt_props _ _).2
  · exact (sqrt_props _ _).2
  · rw [← map_pow, (sqrt_props _ _).1, map_add, map_one, map_pow, map_mul, substAlgHom_X,
      show ev x hx (MvPowerSeries.C half) = MvPowerSeries.C half from
        (ev x hx).commutes half]
    exact (sqrt_props _ _).1.symm

private lemma hcal {σ : Type*} (x : B (σ := σ)) (hx : MvPowerSeries.constantCoeff x = 0) :
    ev x hx hSeries = (posS x hx) ^ 2 - 1 := by
  rw [heval]
  calc
    x * posS x hx = (posS x hx - negS x hx) * posS x hx :=
      congrArg (· * posS x hx) (pm x hx).2.1.symm
    _ = _ := by linear_combination -(pm x hx).1

private lemma keval {σ : Type*} (x : B (σ := σ)) (hx : MvPowerSeries.constantCoeff x = 0)
    (P N : B (σ := σ)) (ep : MvPowerSeries.constantCoeff P = 1) (pn : P * N = 1)
    (xp : x = P ^ 2 - 1) : ev x hx kSeries = P - N := by
  have sr : sqr x hx = P :=
    sqrt_unique (sqrt_props _ _).2 ep (by rw [(sqrt_props _ _).1, xp]; ring)
  have prod := congrArg (ev x hx) negativeInv; rw [map_mul, map_one] at prod
  change sqr x hx * _ = 1 at prod; rw [sr] at prod
  have eq := (IsUnit.of_mul_eq_one N pn).mul_right_inj.mp (prod.trans pn.symm)
  rw [kSeries, map_mul, substAlgHom_X, eq, xp]; linear_combination P * pn

private lemma identify {σ : Type*} (x : B (σ := σ))
    (hx : MvPowerSeries.constantCoeff x = 0) (P N : B (σ := σ)) (e : x = P - N)
    (ep : MvPowerSeries.constantCoeff P = 1) (en : MvPowerSeries.constantCoeff N = 1)
    (pn : P * N = 1) : posS x hx = P := by cases e; exact recover P N ep en pn

private lemma conjFun {σ : Type*} (x : B (σ := σ))
    (hx : MvPowerSeries.constantCoeff x = 0) :
    ev (3 * x + x ^ 3) (by simp [hx]) hSeries = (1 + ev x hx hSeries) ^ 3 - 1 := by
  let P := posS x hx; let N := negS x hx; obtain ⟨pn, sub, ep, en⟩ := pm x hx
  change P * N = 1 at pn; change P - N = x at sub
  have cub : 3 * x + x ^ 3 = P ^ 3 - N ^ 3 := by
    rw [← sub]
    linear_combination -3 * (P - N) * pn
  have pm3 : P ^ 3 * N ^ 3 = 1 := by rw [← mul_pow, pn, one_pow]
  rw [hcal, hcal]
  have ps : posS (3 * x + x ^ 3) (by simp [hx]) = P ^ 3 := by
    exact
      identify _ _ (P ^ 3) (N ^ 3) cub
        ((map_pow _ P 3).trans
          (by rw [show MvPowerSeries.constantCoeff P = 1 from ep, one_pow]))
        ((map_pow _ N 3).trans
          (by rw [show MvPowerSeries.constantCoeff N = 1 from en, one_pow]))
        pm3
  rw [ps]; change (P ^ 3) ^ 2 - 1 = (1 + (P ^ 2 - 1)) ^ 3 - 1; ring

private lemma lawFun {σ : Type*} (x y : B (σ := σ))
    (hx : MvPowerSeries.constantCoeff x = 0) (hy : MvPowerSeries.constantCoeff y = 0) :
    let f := x * SRoot y hy + y * SRoot x hx
    ev f
        (by
          change MvPowerSeries.constantCoeff (x * SRoot y hy + y * SRoot x hx) = 0
          simp [hx, hy])
        hSeries =
      ev x hx hSeries + ev y hy hSeries + (ev x hx hSeries) * (ev y hy hSeries) := by
  intro f
  obtain ⟨px, dx, epx, enx⟩ := pm x hx; obtain ⟨py, dy, epy, eny⟩ := pm y hy
  let U := posS x hx * posS y hy; let V := negS x hx * negS y hy
  have uv : U * V = 1 := by
    change (_ * _) * (_ * _) = 1
    rw [mul_mul_mul_comm, px, py, mul_one]
  have diff : f = U - V := by
    dsimp only [f, U, V, posS, negS]
    have hh : 2 * (MvPowerSeries.C half : B (σ := σ)) = 1 := by
      simpa [map_ofNat] using congrArg (MvPowerSeries.C (σ := σ)) halfEq
    linear_combination -(x * SRoot y hy + y * SRoot x hx) * hh
  have ps : posS f (by dsimp only [f]; simp [hx, hy]) = U := by
    apply identify _ _ U V diff _ _ uv
    · rw [show MvPowerSeries.constantCoeff U = _ from map_mul _ _ _, epx, epy, one_mul]
    · rw [show MvPowerSeries.constantCoeff V = _ from map_mul _ _ _, enx, eny, one_mul]
  rw [hcal, hcal, hcal, ps]; dsimp only [U]; ring

/--
**An integral square-root coordinate identifies the sparse ternary and multiplicative laws.**
The strict coordinate h(T)=T·(T/2+√(1+T²/4)) sends 3T+T³ to (1+U)³−1. Its inverse is
U/√(1+U), and the formal group law $F$ over $\mathbb Z_3$ with $[3]_F(T)=3T+T^3$ is transported to
$U+V+UV$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03, I, Examples 2.10(a) and 2.13 and Corollary 2.16, pp. 32–34. Milne gives the normalized isomorphism; the square-root expressions and the addition law are derived here.
-/
public theorem three_adic_sparse_lubin_tate_explicit_strict_isomorphism :
    letI ternaryCoordinatePrime : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (c : ℤ_[3]) (r h k : PowerSeries ℤ_[3]),
      2 * c = 1 ∧
        r = binomialSeries ℤ_[3] c ∧
          r ^ 2 = 1 + X ∧
            constantCoeff r = 1 ∧
              h = X * (C c * X + r.subst ((C c * X) ^ 2)) ∧
                k * r = X ∧
                  coeff 1 h = 1 ∧
                    h.subst k = X ∧
                      k.subst h = X ∧
                        h.subst (3 * X + X ^ 3) = (1 + h) ^ 3 - 1 ∧
                          (let x := MvPowerSeries.X (0 : Fin 2) (R := ℤ_[3])
                          let y := MvPowerSeries.X (1 : Fin 2) (R := ℤ_[3])
                          h.subst
                              (x * r.subst ((MvPowerSeries.C c * y) ^ 2) +
                                y * r.subst ((MvPowerSeries.C c * x) ^ 2)) =
                            h.subst x + h.subst y + h.subst x * h.subst y) := by
  refine
    ⟨half, rootSeries, hSeries, kSeries, halfEq, rfl, rootsq,
      binomialSeries_constantCoeff _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change X * (C half * X + ev _ _ rootSeries) = _; rw [ev, coe_substAlgHom]; rfl
  · change (X * binomialSeries R (-half)) * rootSeries = X
    rw [mul_assoc, mul_comm _ rootSeries, negativeInv, mul_one]
  · change coeff 1 (X * posS X _) = 1
    rw [show 1 = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
    exact (pm X constantCoeff_X).2.2.1
  · have cc : constantCoeff kSeries = 0 := by simp [kSeries]
    let x := (X : PowerSeries R); let P := rootSeries; let N := binomialSeries R (-half)
    have hx : constantCoeff x = 0 := constantCoeff_X
    have kn : kSeries = P - N := by
      dsimp only [kSeries, P, N]
      rw [show X = rootSeries ^ 2 - 1 from by
      rw [rootsq]; ring]
      linear_combination rootSeries * negativeInv
    change subst kSeries hSeries = X
    rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' cc),
      show substAlgHom (R := R) _ hSeries = ev kSeries cc hSeries from rfl,
      hcal kSeries cc]
    have ps : posS kSeries cc = P :=
      identify _ _ P N kn (binomialSeries_constantCoeff _)
        (binomialSeries_constantCoeff _) negativeInv
    rw [ps, rootsq]; ring
  · have hx : constantCoeff hSeries = 0 := by simp [hSeries]
    let x := (X : PowerSeries R)
    have P := pm x (show constantCoeff x = 0 from constantCoeff_X)
    have eq : hSeries = posS x constantCoeff_X ^ 2 - 1 := by
      dsimp only [hSeries]
      linear_combination -(posS x constantCoeff_X) * P.2.1 - P.1
    rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' hx)]
    exact (keval hSeries hx _ _ P.2.2.1 P.1 eq).trans P.2.1
  · have hx : MvPowerSeries.constantCoeff (X : PowerSeries R) = 0 := constantCoeff_X
    have HH := conjFun X hx; rw [heval (X : PowerSeries R) hx] at HH
    simpa only [ev, coe_substAlgHom, hSeries] using HH
  · intro x y
    have hx : MvPowerSeries.constantCoeff x = 0 := MvPowerSeries.constantCoeff_X _
    have hy : MvPowerSeries.constantCoeff y = 0 := MvPowerSeries.constantCoeff_X _
    have HH := lawFun x y hx hy; dsimp only at HH
    simpa only [ev, coe_substAlgHom, SRoot, sqr] using HH


end PowerSeries
