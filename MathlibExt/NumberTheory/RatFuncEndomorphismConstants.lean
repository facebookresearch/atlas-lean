/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.FieldHomomorphisms
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Field endomorphisms of rational functions over the reals and the p-adics

## References

* Keith Conrad, *Field automorphisms of ℝ and ℚₚ*, §5.
-/

namespace RatFunc
open Polynomial

private lemma constant_of_high_powers {K : Type*} [Field K] (x : RatFunc K)
    (many : ∀ N : ℕ, ∃ n > N, ∃ y : RatFunc K, y ^ n = x) : ∃ c, x=C c := by
  classical
  by_contra nx
  have xn : x≠0 := fun e => nx ⟨0,by rw [e,map_zero]⟩
  obtain ⟨n,hn,y,ey⟩ := many (max x.num.natDegree x.denom.natDegree)
  have npos : 0<n := by omega
  have yz : y≠0 := by rintro rfl; rw [zero_pow npos.ne'] at ey; exact xn ey.symm
  have frac : x.num*y.denom^n=y.num^n*x.denom :=
    (num_mul_eq_mul_denom_iff (pow_ne_zero _ y.denom_ne_zero)).mpr (by
      rw [map_pow,map_pow,←div_pow,num_div_denom,ey])
  have cop := (y.isCoprime_num_denom.pow (m := n) (n := n))
  have da : y.num^n ∣ x.num := cop.dvd_of_dvd_mul_right (frac ▸ dvd_mul_right ..)
  have db : y.denom^n ∣ x.denom := cop.symm.dvd_of_dvd_mul_left (frac.symm ▸ dvd_mul_left ..)
  have ra := natDegree_le_of_dvd da (num_ne_zero xn)
  have rb := natDegree_le_of_dvd db x.denom_ne_zero
  rw [natDegree_pow] at ra rb
  obtain ⟨c,hc⟩ := y.eq_C_iff.mpr
    ⟨by nlinarith [le_max_left x.num.natDegree x.denom.natDegree],
      by nlinarith [le_max_right x.num.natDegree x.denom.natDegree]⟩
  exact nx ⟨c^n,by rw [←ey,hc,map_pow]⟩

private lemma fixed {K : Type*} [Field K] (f : RatFunc K →+* RatFunc K)
    (h : ∀ x : K, ∃ c, f (C x)=C c) (rigid : ∀ g : K →+* K, g=RingHom.id K) :
    ∀ x : K, f (C x)=C x := by
  classical
  choose v hv using h
  let g : K →+* K := {
    toFun := v
    map_one' := C_injective (by rw [←hv,map_one,map_one])
    map_zero' := C_injective (by rw [←hv,map_zero,map_zero])
    map_add' := fun x y => C_injective (by rw [←hv,map_add,map_add,map_add,hv,hv])
    map_mul' := fun x y => C_injective (by rw [←hv,map_mul,map_mul,map_mul,hv,hv]) }
  intro x; rw [hv]; exact congrArg C (DFunLike.congr_fun (rigid g) x)

/-- **Unital endomorphisms of the two rational-function fields fix every constant.**
Every unital ring endomorphism $f$ of $\mathbb R(t)$ maps each constant rational function $C(x)$,
for $x\in\mathbb R$, to itself; and for every prime $p$, every unital ring endomorphism $f$ of
$\mathbb Q_p(t)$ maps each constant rational function $C(x)$, for $x\in\mathbb Q_p$, to itself.
No linearity over the constants, surjectivity or continuity is assumed.

Source: Keith Conrad, [*Field automorphisms of ℝ and ℚₚ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/autRandQp.pdf), Theorems 5.1–5.3, pp. 4–5 (rational-function extension). -/
public theorem real_padic_ratfunc_endomorphisms_fix_constants :
    (∀ f : RatFunc ℝ →+* RatFunc ℝ, ∀ x : ℝ, f (C x)=C x) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∀ f : RatFunc ℚ_[p] →+* RatFunc ℚ_[p], ∀ x : ℚ_[p], f (C x)=C x := by
  constructor
  · intro f; apply fixed f _ (fun g => Subsingleton.elim ..); intro x
    have nonneg (x : ℝ) (hx : 0≤x) : ∃ c, f (C x)=C c := by
      apply constant_of_high_powers; intro N; let n := N+1
      refine ⟨n,by dsimp [n]; omega,f (C (x^(1/(n:ℝ)))),?_⟩
      rw [←map_pow,←map_pow,one_div,Real.rpow_inv_natCast_pow hx (Nat.succ_ne_zero N)]
    by_cases h : 0≤x
    · exact nonneg x h
    · obtain ⟨c,e⟩ := nonneg (-x) (by linarith); exact ⟨-c,by simpa using congrArg Neg.neg e⟩
  · intro p _ f; apply fixed f _ Padic.ringHom_eq_id; intro x
    have integral (z : ℤ_[p]) : ∃ c, f (C (z:ℚ_[p]))=C c := by
      let v := 1+(p:ℤ_[p])*z
      obtain ⟨c,hc⟩ : ∃ c, f (C (v:ℚ_[p]))=C c := by
        apply constant_of_high_powers; intro N; let n := p*(N+1)+1
        have hp := (Fact.out : p.Prime).two_le
        have nd : ¬p∣n := by
          intro h; exact (Fact.out : p.Prime).not_dvd_one
            ((Nat.dvd_add_right (dvd_mul_right p (N+1))).mp h)
        obtain ⟨w,ew⟩ := PadicInt.exists_pow_eq_of_dvd_sub_one (v := v) (by dsimp [v]; simp) nd
        refine ⟨n,by dsimp [n]; nlinarith,f (C (w:ℚ_[p])),?_⟩
        rw [←map_pow,←map_pow]; exact congrArg (fun s : ℤ_[p] => f (C (s:ℚ_[p]))) ew
      use (c-1)/p
      have pn : (p:RatFunc ℚ_[p])≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      dsimp [v] at hc; simp only [map_add,map_mul,map_natCast,map_one] at hc
      rw [map_div₀,map_sub,map_one,map_natCast]; apply (eq_div_iff pn).mpr; linear_combination hc
    obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) x
    obtain ⟨A,hA⟩ := integral a; obtain ⟨B,hB⟩ := integral b
    use A/B; rw [←e,map_div₀,map_div₀,map_div₀]; rw [←hA,←hB]; rfl

end RatFunc
