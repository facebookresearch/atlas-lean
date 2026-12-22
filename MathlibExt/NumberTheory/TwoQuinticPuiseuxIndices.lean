/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

namespace MetaMathlibExt
namespace QuinticParameters
open Polynomial
private abbrev S := PowerSeries ℂ
private noncomputable abbrev U : S := PowerSeries.X
private noncomputable abbrev cc : S →+* ℂ := PowerSeries.constantCoeff
private noncomputable abbrev f (b : Bool) (e : ℕ) : S[X] :=
  X ^ 5 - C (U ^ e) * X ^ (if b then 2 else 1) + C (U ^ (if b then 2 * e else e))
private lemma deg (b : Bool) (e : ℕ) : (f b e).Monic ∧ (f b e).natDegree = 5 := by
  have hd : (f b e).natDegree = 5 := by
    cases b <;> unfold f <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
        compute_degree <;> norm_num
  exact ⟨by rw [Monic, leadingCoeff, hd]; cases b <;> simp only [f, Bool.false_eq_true,
      ite_false, ite_true, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C] <;>
      norm_num, hd⟩
private lemma liftRoot (g : S[X]) (hm : g.Monic) (c : ℂ)
    (hc : cc (g.eval (PowerSeries.C c)) = 0) (hd : cc (g.derivative.eval (PowerSeries.C c)) ≠ 0) :
    ∃ v : S, g.eval v = 0 ∧ cc v = c := by
  let I := Ideal.span ({U} : Set S)
  have hi (v : S) : v ∈ I ↔ cc v = 0 := Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff
  have unitDer : IsUnit (g.derivative.eval (PowerSeries.C c)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨v, hv, hc'⟩ := HenselianRing.is_henselian (I := I) g hm (PowerSeries.C c)
    ((hi _).mpr hc) (unitDer.map (Ideal.Quotient.mk I))
  refine ⟨v, hv, sub_eq_zero.mp ?_⟩
  simpa only [map_sub, PowerSeries.constantCoeff_C] using (hi _).mp hc'
private lemma lead {v : S} {a : ℂ} (hv : cc v = a) (ha : a ≠ 0) (d : ℕ) :
    (U ^ d * v).order = d ∧ PowerSeries.coeff d (U ^ d * v) = a := by
  have hu := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (hv ▸ ha))
  rw [PowerSeries.order_mul, PowerSeries.order_X_pow, PowerSeries.order_zero_of_isUnit hu, add_zero]
  exact ⟨rfl, by simpa only [PowerSeries.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff] using hv⟩
private def HasRoot (b : Bool) (e d : ℕ) (a : ℂ) := ∃ r : S,
  (f b e).IsRoot r ∧ r.order = d ∧ PowerSeries.coeff d r = a
private lemma five (a : ℂ) (ha : a ^ 5 = -1) : HasRoot false 5 1 a := by
  have nz : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  let g : S[X] := X ^ 5 - C U * X + 1
  have hm : g.Monic := by
    have d : g.natDegree = 5 := by unfold g; compute_degree <;> norm_num
    rw [Monic, leadingCoeff, d]
    simp only [g, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_one, coeff_X]
    norm_num
  obtain ⟨v, hv, hc⟩ := liftRoot g hm a (by simp [g, cc, ha]) (by norm_num [g, cc,
      derivative_C, derivative_X_pow, eval_add, eval_sub, map_ofNat, nz])
  refine ⟨U ^ 1 * v, ?_, lead hc nz 1⟩
  change (f false 5).eval _ = 0
  simp only [g, eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_mul, eval_C] at hv
  simp only [f, Bool.false_eq_true, ite_false, eval_add, eval_sub, eval_pow, eval_X,
      eval_mul, eval_C, pow_one]
  linear_combination U ^ 5 * hv
private lemma three (a : ℂ) (ha : a ^ 3 = 1) : HasRoot true 6 2 a := by
  have nz : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  let t : S := U ^ 2
  let g : S[X] := X ^ 5 - X ^ 2 + Polynomial.C t
  have hm : g.Monic := by
    have d : g.natDegree = 5 := by unfold g; compute_degree <;> norm_num
    rw [Monic, leadingCoeff, d]
    simp only [g, coeff_add, coeff_sub, coeff_X_pow, coeff_C]
    norm_num
  obtain ⟨v, hv, hc⟩ := liftRoot g hm a (by simp [g, t, cc]; linear_combination a ^ 2 * ha)
    (by simp only [g, derivative_C, derivative_X_pow, eval_sub, eval_mul, eval_pow, eval_X,
        map_add, map_sub, map_mul, map_pow, map_natCast, PowerSeries.constantCoeff_C,
        add_zero]; norm_num only [Nat.reduceSub, Polynomial.derivative_C, Polynomial.eval_zero,
        Polynomial.eval_ofNat, map_ofNat, Polynomial.eval_natCast, map_natCast, map_zero,
        add_zero, pow_one] ; intro eq; apply nz; linear_combination (eq - 5 * a * ha) / 3)
  refine ⟨U ^ 2 * v, ?_, lead hc nz 2⟩
  change (f true 6).eval _ = 0
  simp only [g, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hv
  simp only [f, ite_true, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  linear_combination U ^ 10 * hv
private lemma two (a : ℂ) (ha : a ^ 2 = 1) : HasRoot true 6 3 a := by
  have nz : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  let t : S := U ^ 3
  let g : S[X] := X ^ 5 - X ^ 3 + Polynomial.C t
  have hm : g.Monic := by
    have d : g.natDegree = 5 := by unfold g; compute_degree <;> norm_num
    rw [Monic, leadingCoeff, d]
    simp only [g, coeff_add, coeff_sub, coeff_X_pow, coeff_C]
    norm_num
  obtain ⟨v, hv, hc⟩ := liftRoot g hm a (by simp [g, t, cc]; linear_combination a ^ 3 * ha)
    (by simp only [g, derivative_C, derivative_X_pow, eval_sub, eval_mul, eval_pow, eval_X,
        map_add, map_sub, map_mul, map_pow, map_natCast, PowerSeries.constantCoeff_C,
        add_zero]; norm_num only [Nat.reduceSub, Polynomial.derivative_C, Polynomial.eval_zero,
        Polynomial.eval_ofNat, map_ofNat, Polynomial.eval_natCast, map_natCast, map_zero,
        add_zero, pow_one] ; intro eq; have bad : (2 : ℂ) = 0 := by linear_combination eq - (5
        * a ^ 2 + 2) * ha
        norm_num at bad)
  have unit : IsUnit v := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
      (hc ▸ nz))
  obtain ⟨q, rfl⟩ := unit
  let w : S := ↑q⁻¹
  have prod : (q : S) * w = 1 := q.mul_inv
  have cw : cc w = a := by
    apply mul_left_cancel₀ nz
    rw [←hc, ←map_mul, prod, map_one, hc, ←pow_two, ha]
  refine ⟨U ^ 3 * w, ?_, lead cw nz 3⟩
  change (f true 6).eval _ = 0
  simp only [g, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hv
  simp only [f, ite_true, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  have v1 : (q : S) ^ 5 * w ^ 5 = 1 := by rw [←mul_pow, prod, one_pow]
  have v2 : (q : S) ^ 3 * w ^ 5 = w ^ 2 := by
    calc _ = ((q : S) * w) ^ 3 * w ^ 2 := by ring
         _ = _ := by rw [prod, one_pow, one_mul]
  linear_combination U ^ 12 * (w ^ 5 * hv - v1 + v2)

private lemma splitsFive {b : Bool} {e : ℕ} {ι : Type} [Fintype ι] (hcard : Fintype.card ι = 5)
    (v : ι → S) (hi : Function.Injective v) (hv : ∀ i, (f b e).IsRoot (v i)) : (f b e).Splits := by
  classical
  have hd := deg b e
  have sub : Finset.univ.image v ⊆ (f b e).roots.toFinset := fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hd.1.ne_zero).mpr (hv i))
  have bd := (Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, hcard, ←hd.2] at bd
  exact splits_iff_card_roots.mpr (le_antisymm (card_roots' _) bd)
private lemma minimal : (f false 5).Splits ∧ (f true 6).Splits := by
  classical
  let w := Complex.exp (2 * Real.pi * Complex.I / 5)
  have pr : IsPrimitiveRoot w 5 := Complex.isPrimitiveRoot_exp _ (by decide)
  let a (i : Fin 5) := -(w ^ i.val)
  have aa (i : Fin 5) : (a i) ^ 5 = -1 := by
    simp only [a, (by decide : Odd 5).neg_pow]; rw [pow_right_comm, pr.pow_eq_one, one_pow]
  choose v h ord co using fun i => five (a i) (aa i)
  constructor
  · apply splitsFive (Fintype.card_fin 5) v _ h
    intro i j eq; apply Fin.ext; apply pr.pow_inj i.isLt j.isLt
    exact neg_inj.mp ((co i).symm.trans ((congrArg (PowerSeries.coeff 1) eq).trans (co j)))
  · let z := Complex.exp (2 * Real.pi * Complex.I / 3)
    have p3 : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp _ (by decide)
    have zs (i : Fin 3) : (z ^ i.val) ^ 3 = 1 := by rw [pow_right_comm, p3.pow_eq_one, one_pow]
    choose v3 hv3 ho3 hc3 using fun i => three _ (zs i)
    let sign : Bool → ℂ := fun b => if b then 1 else -1
    have ss (i : Bool) : (sign i) ^ 2 = 1 := by cases i <;> norm_num [sign]
    choose v2 hv2 ho2 hc2 using fun i => two _ (ss i)
    refine splitsFive (ι := Fin 3 ⊕ Bool) (by simp) (Sum.elim v3 v2) ?_ ?_
    · rintro (i|i) (j|j) e
      · apply congrArg Sum.inl; apply Fin.ext; apply p3.pow_inj i.isLt j.isLt
        exact (hc3 i).symm.trans ((congrArg (PowerSeries.coeff 2) e).trans (hc3 j))
      · have bad := (ho3 i).symm.trans ((congrArg PowerSeries.order e).trans (ho2 j))
        norm_num at bad
      · have bad := (ho2 i).symm.trans ((congrArg PowerSeries.order e).trans (ho3 j))
        norm_num at bad
      · have eq := (hc2 i).symm.trans ((congrArg (PowerSeries.coeff 3) e).trans (hc2 j))
        cases i <;> cases j <;> first | rfl | norm_num [sign] at eq
    · rintro (i|i)
      · exact hv3 _
      · exact hv2 _
private noncomputable abbrev expU (d : ℕ) (hd : d ≠ 0) := (PowerSeries.expand (R := ℂ) d
    hd).toRingHom
private lemma baseChange (b : Bool) (e d : ℕ) (hd : d ≠ 0) :
    (f b e).map (expU d hd) = f b (e * d) := by
  cases b <;> simp only [f, Bool.false_eq_true, ite_false, ite_true, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C,
    map_pow, expU, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.expand_X, ←pow_mul]
  all_goals simp only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
private lemma compatible {b : Bool} {e d j : ℕ} (he : e ≠ 0) (hd : d ≠ 0) {a : ℂ}
    (h : HasRoot b d j a) (hs : (f b e).Splits) : d ∣ e * j := by
  obtain ⟨r, hr, ord, _⟩ := h
  let x := expU e he r
  have mem : x ∈ ((f b e).map (expU d hd)).roots := by
    rw [baseChange, Nat.mul_comm e d, ←baseChange b d e he]
    apply (mem_roots ((deg b d).1.map _).ne_zero).mpr
    change ((f b d).map (expU e he)).eval (expU e he r) = 0
    rw [eval_map, eval₂_at_apply, hr.eq_zero, map_zero]
  rw [hs.roots_map_of_ne_zero ((deg b e).1.map _).ne_zero] at mem
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp mem
  have o := congrArg PowerSeries.order hy
  change (PowerSeries.expand d hd y).order = (PowerSeries.expand e he r).order at o
  rw [PowerSeries.order_expand, PowerSeries.order_expand, ord] at o
  exact ⟨y.order.toNat, by simpa [nsmul_eq_mul] using (congrArg ENat.toNat o).symm⟩
private lemma mult {b : Bool} {d e : ℕ} (he : e ≠ 0) (hs : (f b d).Splits) (hd : d ∣ e) :
    (f b e).Splits := by
  obtain ⟨k, rfl⟩ := hd; have hk := right_ne_zero_of_mul he
  exact baseChange b d k hk ▸ hs.map (expU k hk)
end QuinticParameters
open QuinticParameters Polynomial

/-- **Least Puiseux denominators for two quintics.**
After substituting $X=U^e$ with $e>0$, the quintic $T^5-XT+X$ splits over the complex
power series precisely when $5$ divides $e$. At $e=5$ its five roots have order one and
leading coefficients the fifth roots of $-1$. The quintic $T^5-XT^2+X^2$ splits precisely
when $6$ divides $e$. At $e=6$ there are three roots of order two with leading coefficients
the cube roots of unity, and two of order three with leading coefficients $1$ and $-1$.

Source: the two splittings are posed as an exercise in Paul Garrett, *Number theory exercises
04*, exercise 04.4, p. 1,
<https://www-users.cse.umn.edu/~garrett/m/number_theory/exercises/noth-ex-10-17-2011.pdf#page=1>.
The least denominators and exact leading coefficients are derived here. -/
public theorem least_puiseux_denominators_for_two_quintics :
    let U : PowerSeries ℂ := PowerSeries.X
    let p (e : ℕ) : (PowerSeries ℂ)[X] := X ^ 5 - C (U ^ e) * X + C (U ^ e)
    let q (e : ℕ) : (PowerSeries ℂ)[X] := X ^ 5 - C (U ^ e) * X ^ 2 + C (U ^ (2 * e))
    let root (g : (PowerSeries ℂ)[X]) (d : ℕ) (a : ℂ) := ∃ v : PowerSeries ℂ,
      g.IsRoot v ∧ v.order = d ∧ PowerSeries.coeff d v = a
    (∀ e : ℕ, e ≠ 0 → ((p e).Splits ↔ 5 ∣ e) ∧ ((q e).Splits ↔ 6 ∣ e)) ∧
      (∀ a : ℂ, a ^ 5 = -1 → root (p 5) 1 a) ∧
      (∀ a : ℂ, a ^ 3 = 1 → root (q 6) 2 a) ∧ (∀ a : ℂ, a ^ 2 = 1 → root (q 6) 3 a) := by
  intro U p q root
  have ep (e : ℕ) : p e = f false e := by simp [p, f, U]
  have eq (e : ℕ) : q e = f true e := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he; rw [ep, eq]
    refine ⟨⟨?_, mult he minimal.1⟩, ⟨?_, mult he minimal.2⟩⟩
    · intro hs
      simpa using compatible (b := false) he (d := 5) (by decide) (five (-1) (by norm_num)) hs
    · intro hs
      have h2 := compatible (b := true) he (d := 6) (by decide) (three 1 (by norm_num)) hs
      have h3 := compatible (b := true) he (d := 6) (by decide) (two 1 (by norm_num)) hs; omega
  · intro a ha; rw [ep]; exact five a ha
  · exact three
  · exact two
end MetaMathlibExt
