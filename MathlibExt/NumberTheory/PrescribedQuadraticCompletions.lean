/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.PrescribedSquareClasses
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.Algebra.QuadraticAlgebra.BaseChange
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic

namespace MetaMathlibExt
open QuadraticAlgebra Rat.Place
open scoped TensorProduct
noncomputable section

public instance conradPlacePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

private lemma local_radical (K : Type*) [Field K] [CharZero K] (E : Type*) [Field E]
    [Algebra K E] [Algebra.IsQuadraticExtension K E] :
    ∃ d : Kˣ, Nonempty (QuadraticAlgebra K (d:K) 0 ≃ₐ[K] E) := by
  classical
  let invTwo : Invertible (2:K) := invertibleOfNonzero two_ne_zero
  obtain ⟨a,b,⟨e⟩⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R:=K) (A:=E)
  have ns : ¬IsSquare (QuadraticAlgebra.discr a b) := by
    apply isField_iff_not_isSquare_discr.mp
    exact e.symm.toRingEquiv.isField (Field.toIsField E)
  have nz : QuadraticAlgebra.discr a b ≠ 0 := fun h ↦ ns (by rw [h]; exact ⟨0,by simp⟩)
  exact ⟨Units.mk0 _ nz, ⟨((e.trans (algEquivDiscrZero a b)).symm)⟩⟩

private lemma local_sq (p : Nat.Primes) (n : ℕ) (h8 : n ≡ 1 [MOD 8])
    (h : n ≡ 1 [MOD p.val]) : IsSquare (n : ℚ_[p.val]) := by
  have H : IsSquare (n : ℤ_[p.val]) := by
    by_cases h2 : p.val=2
    · obtain ⟨p, hp⟩ := p; change p = 2 at h2; subst p
      apply PadicInt.isSquare_of_toZModPow_three_eq_one
      rw [map_natCast]; simpa using (ZMod.natCast_eq_natCast_iff n 1 8).2 h8
    · have eq : PadicInt.toZMod (n : ℤ_[p.val])=1 := by
        rw [map_natCast]; simpa using (ZMod.natCast_eq_natCast_iff n 1 _).2 h
      apply PadicInt.isSquare_of_isSquare_toZMod h2 (by rw [eq]; exact one_ne_zero)
      rw [eq]; exact ⟨1,by simp⟩
  obtain ⟨r, hr⟩ := H
  refine ⟨(r : ℚ_[p.val]), ?_⟩
  simpa only [PadicInt.coe_natCast,PadicInt.coe_mul] using
    congrArg (fun z : ℤ_[p.val] ↦ (z : ℚ_[p.val])) hr

private lemma initial (S : Finset Nat.Primes) (a : (p : S) → ℚ_[p.val.val]ˣ) :
    ∃ q : ℚ, q < 0 ∧ ∀ p : S, ∃ y : ℚ_[p.val.val],
      (q : ℚ_[p.val.val]) = a p * y ^ 2 := by
  classical
  let T := insert Rat.Place.infinite (S.image Rat.Place.finite)
  let A (v : Rat.Place) : (CompletedField v)ˣ := match v with
    | .infinite => -1
    | .finite p => if h : p ∈ S then a ⟨p,h⟩ else 1
  obtain ⟨q, _, nz, _, H, _⟩ := Rat.Place.exists_mem_squareClass T (fun v ↦ A v.val)
  have ⟨w,hw⟩ := H ⟨.infinite, Finset.mem_insert_self ..⟩
  change (q:ℝ)= -1 * (w:ℝ)^2 at hw
  refine ⟨q, lt_of_le_of_ne (by exact_mod_cast (show (q:ℝ)≤0 by nlinarith [sq_nonneg w])) nz, ?_⟩
  intro p
  obtain ⟨y,hy⟩ := H ⟨.finite p.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ p.2)⟩
  exact ⟨y, by simpa [A,embedding,p.2] using hy⟩

/-- **Infinitely many quadratic number fields have the specified quadratic local fields.**
Let $S$ be a finite set of places of $\mathbb Q$ and, for each $v\in S$, let $L_v$ be a quadratic
extension of $\mathbb Q_v$. There are infinitely many quadratic fields $K$ with $K\otimes_{\mathbb
Q}\mathbb Q_v\cong L_v$ for every $v\in S$. A negative representative of the prescribed
squareclasses is multiplied by different primes that are squares at every specified place. The
tensor products are isomorphic to the given fields; distinct twists have different squareclasses
already over the rationals.

Source: Brian Conrad, *Global extensions approximating local extensions*, Math 248A, Example 3.2,
p. 5, <https://math.stanford.edu/~conrad/248APage/handouts/localglobal.pdf#page=5>, which states
and proves the existence of infinitely many such fields; this is its degree-two case over ℚ. The
proof here multiplies one representative by primes congruent to 1 modulo $8\prod_{p\in S}p$ and
separates the resulting fields by their $p$-adic valuations. -/
public theorem prescribed_quadratic_completions (S : Finset Nat.Primes) (E : S → Type*)
    [∀ p, Field (E p)] [∀ p : S, Algebra ℚ_[p.val.val] (E p)]
    [∀ p : S, Algebra.IsQuadraticExtension ℚ_[p.val.val] (E p)] :
    ∃ d : ℕ → ℚ, (∀ n, d n < 0 ∧ IsField (QuadraticAlgebra ℚ (d n) 0)) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (QuadraticAlgebra ℚ (d i) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ (d j) 0)) ∧
    ∀ n (p : S), Nonempty ((ℚ_[p.val.val] ⊗[ℚ] QuadraticAlgebra ℚ (d n) 0)
      ≃ₐ[ℚ_[p.val.val]] E p) := by
  classical
  choose a equiv using fun p : S ↦ local_radical ℚ_[p.val.val] (E p)
  obtain ⟨q, neg, matchq⟩ := initial S a
  let m := 8*(∏ p ∈ S, p.val)
  have inf := Nat.infinite_setOfPred_prime_modEq_one (k:=m) (by
    exact mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.2 (fun p _ ↦ p.2.ne_zero)))
  let v := inf.natEmbedding
  let l (n : ℕ) := (v n).val
  have prime (n) : (l n).Prime := (v n).2.1
  have residue (n) : l n ≡ 1 [MOD m] := (v n).2.2
  refine ⟨fun n ↦ q*l n, ?_, ?_, ?_⟩
  · intro n; have hn : q*(l n:ℚ)<0 := mul_neg_of_neg_of_pos neg (by exact_mod_cast (prime n).pos)
    refine ⟨hn, isField_iff_not_isSquare_discr.mpr ?_⟩
    rintro ⟨z,hz⟩; simp only [QuadraticAlgebra.discr_def, zero_pow (by decide : 2≠0),zero_add] at hz
    nlinarith [sq_nonneg z]
  · intro i j ne eq
    obtain ⟨u,hu⟩ := nonempty_algEquiv_iff_of_invertible_two.mp eq
    simp only [QuadraticAlgebra.discr_def,zero_pow (by decide : 2≠0),zero_add] at hu
    have can : (l i : ℚ) = (u:ℚ)^2 * l j := by
      apply mul_left_cancel₀ (show 4*q≠0 from mul_ne_zero (by norm_num) neg.ne)
      linear_combination hu
    let hp : Fact (l i).Prime := ⟨prime i⟩
    have hji : ¬l i ∣ l j := fun h ↦ ne <| v.injective <| Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq (prime i) (prime j)).1 h)
    have val := congrArg (padicValRat (l i)) can
    rw [padicValRat.mul (pow_ne_zero _ u.ne_zero) (by exact_mod_cast (prime j).ne_zero),
      padicValRat.pow, padicValRat.of_nat,padicValRat.of_nat, Nat.Prime.multiplicity_self,
      multiplicity_eq_zero_of_not_dvd hji] at val
    omega
  · intro n p
    obtain ⟨y,hy⟩ := matchq p
    have hn := (residue n).of_dvd (show 8 ∣ m from dvd_mul_right ..)
    have hp := (residue n).of_dvd (show p.val.val ∣ m from dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun r : Nat.Primes ↦ r.val) p.2) _)
    obtain ⟨z,hz⟩ := local_sq p.val (l n) hn hp
    have q0 : (q : ℚ_[p.val.val])≠0 := by exact_mod_cast neg.ne
    have z0 : z≠0 := by
      intro h; rw [h,mul_zero] at hz; exact (Nat.cast_ne_zero.mpr (prime n).ne_zero) hz
    have y0 : y≠0 := by intro h; rw [h,zero_pow (by decide : 2≠0),mul_zero] at hy; exact q0 hy
    let u := Units.mk0 (y*z) (mul_ne_zero y0 z0)
    let e := changeGeneratorEquiv (a p : ℚ_[p.val.val]) 0 u 0 (a':=(q*l n:ℚ)) (b':=0)
      (by push_cast; change _ = (y*z)^2*_ - _ - _; rw [hy,hz]; ring) (by simp)
    have t2 := (baseChangeEquiv ℚ_[p.val.val] (q*l n:ℚ) 0)
    rw [map_zero] at t2
    exact ⟨(t2.trans e).trans (equiv p).some⟩

end
end MetaMathlibExt
