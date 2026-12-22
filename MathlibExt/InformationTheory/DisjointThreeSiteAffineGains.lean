/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Affine calibration private to each evaluation triple

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan writes codewords as polynomial evaluations. The real
three-site projective measurement and the shape recovery are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DisjointThreeSiteAffineGains
open Polynomial Finset Set

/-- **Proportionality test for two pairs of symbol increments.** Compare three
ordered addresses in a bank by the determinant of the adjacent increment pairs.
A separate vertical scale and offset may be used in each bank; the test does
not divide by a possibly zero increment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan evaluates polynomial messages on field addresses. The
real three-site, independently calibrated banks are defined here. -/
noncomputable def aligned (p q : ℝ[X]) (l m r : ℝ) :=
  (p.eval m-p.eval l)*(q.eval r-q.eval m)=(q.eval m-q.eval l)*(p.eval r-p.eval m)

private theorem inside (p q : ℝ[X]) (l m r : ℝ) (lm : l < m) (mr : m < r)
    (pos : ∀ x, 0 < p.derivative.eval x) (hit : aligned p q l m r) :
    ∃ z∈Ioo l r,
      (q.derivative.derivative*p.derivative-q.derivative*p.derivative.derivative).eval z=0 := by
  have inc : StrictMono p.eval := strictMono_of_deriv_pos (fun x ↦ by rw [p.deriv]; exact pos x)
  let h := (q.eval m-q.eval l)/(p.eval m-p.eval l)
  let d := q-C h*p
  have root : q.eval m-q.eval l=h*(p.eval m-p.eval l) :=
    (div_mul_cancel₀ _ (sub_pos.mpr (inc lm)).ne').symm
  have col : q.eval r-q.eval m=h*(p.eval r-p.eval m) := by
    dsimp only [h]; field_simp [(sub_pos.mpr (inc lm)).ne']
    dsimp only [aligned] at hit; linear_combination hit
  have eq₁ : d.eval l=d.eval m := by
    simp only [d,eval_sub,eval_mul,eval_C]; linear_combination -root
  have eq₂ : d.eval m=d.eval r := by simp only [d,eval_sub,eval_mul,eval_C]; linear_combination -col
  obtain ⟨x,hx,dx⟩ := exists_deriv_eq_zero lm d.continuousOn eq₁
  obtain ⟨y,hy,dy⟩ := exists_deriv_eq_zero mr d.continuousOn eq₂
  let g := fun z ↦ q.derivative.eval z/p.derivative.eval z
  have gv z (e : deriv d.eval z=0) : g z=h := by
    dsimp only [g]; apply (div_eq_iff (pos z).ne').mpr
    rw [d.deriv] at e; simpa [d,derivative_mul,sub_eq_zero] using e
  have eq := (gv x dx).trans (gv y dy).symm
  have continuous : Continuous g :=
    q.derivative.continuous.div p.derivative.continuous (fun x ↦ (pos x).ne')
  obtain ⟨z,hz,zero⟩ := exists_deriv_eq_zero (hx.2.trans hy.1) continuous.continuousOn eq
  have grad := (q.derivative.hasDerivAt z).div (p.derivative.hasDerivAt z) (pos z).ne'
  change deriv (q.derivative.eval/p.derivative.eval) z=0 at zero
  rw [grad.deriv] at zero; refine ⟨z,⟨hx.1.trans hz.1,hz.2.trans hy.2⟩,?_⟩
  simp only [eval_sub,eval_mul]
  exact (div_eq_zero_iff.mp zero).resolve_right (pow_ne_zero 2 (pos z).ne')

/-- **Disjoint projective triples identify one global affine word under a slope condition.**
Use finitely many strictly ordered real triples, each ending no later than the
start of the next. The reference polynomial has strictly positive derivative
everywhere. If there are more triples than the degree of the displayed derivative
determinant, matching every bank is equivalent to a single real gain and offset
relating the words. The gain can be zero for a constant rival. Without the slope
condition a nonconstant pair can agree on a triple while the determinant stays
strictly positive everywhere, so that triple supplies no determinant root.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan constructs polynomial evaluation codes over finite
fields. This real projective observation criterion and the failure without the slope condition
are proved here. -/
theorem recover {n : ℕ} (l m r : Fin n → ℝ) (p q : ℝ[X])
    (wide : ∀ i, l i < m i ∧ m i < r i) (sep : ∀ i j, i < j → r i ≤ l j)
    (pos : ∀ x, 0 < p.derivative.eval x) :
    let W := q.derivative.derivative*p.derivative-q.derivative*p.derivative.derivative
    (W.natDegree<n → ((∀ i,aligned p q (l i) (m i) (r i)) ↔ ∃ h b : ℝ,q=C h*p+C b)) ∧
      (let u : ℝ[X] := X^2; let v : ℝ[X] := X^2+X^3-X
       aligned u v (-1) 0 1 ∧ ∀ x,
         0<(v.derivative.derivative*u.derivative-v.derivative*u.derivative.derivative).eval x) := by
  classical
  intro W; constructor
  · intro size; constructor
    · intro hit; have roots i := inside p q _ _ _ (wide i).1 (wide i).2 pos (hit i)
      choose z box root using roots; have Wzero : W=0 := by
        by_contra nz
        have ordered : StrictMono z := fun i j lt ↦
          (box i).2.trans ((sep i j lt).trans_lt (box j).1)
        have bound := card_le_card_of_injOn (s:=univ) (t:=W.roots.toFinset) z
          (fun i _ ↦ Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (root i)))
          ordered.injective.injOn
        rw [card_univ,Fintype.card_fin] at bound
        exact (Nat.not_lt_of_ge (bound.trans (W.roots.toFinset_card_le.trans W.card_roots'))) size
      let g := fun x ↦ q.derivative.eval x/p.derivative.eval x
      have grad x := (q.derivative.hasDerivAt x).div (p.derivative.hasDerivAt x) (pos x).ne'
      have dg x : deriv g x=0 := by
        change deriv (q.derivative.eval/p.derivative.eval) x=0
        rw [(grad x).deriv]; have e := congrArg (eval x) Wzero
        simp only [W,eval_sub,eval_mul,eval_zero] at e; rw [e,zero_div]
      have constant := is_const_of_deriv_eq_zero (fun x ↦ (grad x).differentiableAt) dg
      let h := g 0; have der : (q-C h*p).derivative=0 := by
        apply Polynomial.funext; intro x; have e := (div_eq_iff (pos x).ne').mp (constant x 0)
        simpa [derivative_mul] using sub_eq_zero.mpr e
      obtain ⟨b,e⟩ : ∃ b : ℝ,q-C h*p=C b := ⟨_,eq_C_of_derivative_eq_zero der⟩
      exact ⟨h,b,by linear_combination e⟩
    · rintro ⟨h,b,rfl⟩ i; simp [aligned]; ring
  · intro u v; constructor
    · norm_num [aligned,u,v]
    · intro x; simp [u,v,derivative_pow,derivative_mul]; nlinarith only [sq_nonneg x]

end MathlibExt.InformationTheory.DisjointThreeSiteAffineGains
