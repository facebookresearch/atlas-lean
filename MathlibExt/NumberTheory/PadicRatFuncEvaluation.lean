/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Tactic

/-!
# Transcendental p-adic evaluations of rational functions

## References

* Keith Conrad, *Ostrowski's theorem for F(T)*, Example 4.
-/

namespace RatFunc
open scoped IntermediateField
attribute [local instance 1100] RatFunc.instAlgebraOfPolynomial

/-- **Different transcendental p-adic evaluations give inequivalent absolute values.**
Fix a prime $p$. For every $p$-adic number $a$ transcendental over $\mathbb Q$, there is a
$\mathbb Q$-algebra embedding $\mathrm{ev}_a$ of $\mathbb Q(T)$ into $\mathbb Q_p$ sending $T$
to $a$, and an absolute value $v_a$ on $\mathbb Q(T)$ with $v_a(r)=\|\mathrm{ev}_a(r)\|$ for
every $r$, the pullback of the $p$-adic norm. Each $v_a$ restricts to the $p$-adic absolute
value on rational constants, and for two such points $a,b$, $v_a$ and $v_b$ are equivalent
if and only if $a=b$. The statement does not assert that such points exist.

Source: Keith Conrad, [*Ostrowski's theorem for F(T)*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskiF(T).pdf), Example 4, p. 2, gives the evaluation construction and restriction. The criterion distinguishing the evaluation points is derived here. -/
public theorem transcendental_padic_evaluation_absolute_values (p : ℕ) [Fact p.Prime] :
    let T := {a : ℚ_[p] // Transcendental ℚ a}
    ∃ (ev : T → (RatFunc ℚ →ₐ[ℚ] ℚ_[p])) (v : T → AbsoluteValue (RatFunc ℚ) ℝ),
      (∀ a, ev a X = a.val) ∧ (∀ a r, v a r = ‖ev a r‖) ∧
      (∀ a (q : ℚ), v a (C q) = ‖(q:ℚ_[p])‖) ∧
      ∀ a b, (v a).IsEquiv (v b) ↔ a=b := by
  intro T
  let ev (a : T) := (ℚ⟮a.val⟯).val.comp (algEquivOfTranscendental a.val a.2).toAlgHom
  have hx (a : T) : ev a X = a.val := algEquivOfTranscendental_X ..
  have hc (a : T) (q : ℚ) : ev a (C q)=(q:ℚ_[p]) := (ev a).commutes q
  let v (a : T) : AbsoluteValue (RatFunc ℚ) ℝ :=
    (IsAbsoluteValue.toAbsoluteValue (fun x : ℚ_[p] => ‖x‖)).comp
      (f := (ev a).toRingHom) (ev a).injective
  refine ⟨ev,v,hx,fun _ _ => rfl,fun a q => congrArg norm (hc a q),?_⟩
  intro a b; constructor
  · intro h
    obtain ⟨c,_,ec⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
    have eqc := congrFun ec (C (p:ℚ))
    change ‖ev a (C (p:ℚ))‖ ^ c=‖ev b (C (p:ℚ))‖ at eqc
    rw [hc,hc,Rat.cast_natCast,Padic.norm_p] at eqc
    have pp : (1:ℝ)<p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
    have one : c=1 := (Real.rpow_right_inj (by positivity : 0<(p:ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ pp).ne).mp (by rwa [Real.rpow_one])
    have absEq (r) : ‖ev a r‖=‖ev b r‖ := by
      have e := congrFun ec r
      change ‖ev a r‖ ^ c = ‖ev b r‖ at e
      simpa only [one, Real.rpow_one] using e
    have d : (fun x : ℚ_[p] => ‖a.val-x‖) = fun x => ‖b.val-x‖ := by
      apply (Padic.denseRange_ratCast (p := p)).equalizer (continuous_const.sub continuous_id).norm
        (continuous_const.sub continuous_id).norm
      funext q
      change ‖a.val - (q : ℚ_[p])‖ = ‖b.val - (q : ℚ_[p])‖
      have e := absEq (X - C q)
      change ‖(ev a) (X - C q)‖ = ‖(ev b) (X - C q)‖ at e
      have H (t : T) : ev t (X - C q) = t.val - (q : ℚ_[p]) :=
        (map_sub (ev t) X (C q)).trans (congrArg₂ (· - ·) (hx t) (hc t q))
      rwa [H, H] at e
    have same := congrFun d a.val; simp only [sub_self,norm_zero] at same
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp same.symm)).symm
  · rintro rfl; exact AbsoluteValue.IsEquiv.rfl

end RatFunc
