/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Matrix Real Finset
open scoped BigOperators

/-- **Prescribed bit marginals on a saturated support: existence and unique weights.**
List $n+1$ candidate patterns for $n$ bits, with prescribed success chances strictly
between zero and one. Append $1$ to each row of centered bits scaled to unit variance.
There is a positive pairwise-independent law on the list exactly when distinct rows
are orthogonal. Its row weights must be the reciprocals of the squared row lengths.
The criterion allows arbitrary interior biases and does not assume uniform weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.28(a), p. 167, asks for a support bound using orthogonal
characters. The prescribed-marginal existence criterion and unique weights at saturation are
proved here. -/
theorem saturated_pairwise_design {n : ℕ} (x : Fin (n + 1) → Fin n → Bool)
    (p : Fin n → ℝ) (hp : ∀ j, p j ∈ Set.Ioo (0 : ℝ) 1) :
    let X := fun a i => if x a i then (1:ℝ) else 0
    let σ := fun j => sqrt (p j*(1-p j))
    let z := fun a j => (X a j-p j)/σ j
    let K := fun a b => 1+∑ j,z a j*z b j
    let ok := fun w : Fin (n + 1) → ℝ => (∀ a,0<w a) ∧ (∑ a,w a)=1 ∧
      (∀ j,(∑ a,w a*X a j)=p j) ∧ ∀ i j,i≠j → (∑ a,w a*(X a i*X a j))=p i*p j
    (∀ w,ok w ↔ (∀ a b,a≠b → K a b=0) ∧ ∀ a,w a=1/K a a) ∧
      ((∃ w,ok w) ↔ ∀ a b,a≠b → K a b=0) := by
  classical
  intro X σ z K ok
  have sd i : 0<σ i := sqrt_pos.mpr (mul_pos (hp i).1 (sub_pos.mpr (hp i).2))
  have ss i : σ i^2=p i*(1-p i) := sq_sqrt (mul_nonneg (hp i).1.le (sub_nonneg.mpr (hp i).2.le))
  have xx a i : X a i*X a i=X a i := by simp [X]
  have pk a : 0<K a a := by
    dsimp only [K]; linarith only [sum_nonneg (s := univ) (fun j _ => mul_self_nonneg (z a j))]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun a => Fin.cases 1 (z a)
  have az b j : A b j.succ=z b j := rfl
  have char w : ok w ↔ (∀ a b,a≠b → K a b=0) ∧ ∀ a,w a=1/K a a := by
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i a => w a*A a i
    have row a b : (A*B) a b=w b*K a b := by
      rw [Matrix.mul_apply,Fin.sum_univ_succ]
      change 1*(w b*1)+(∑ i : Fin n,A a i.succ*(w b*A b i.succ))=_
      rw [mul_one,one_mul]; dsimp only [K]; rw [mul_add,mul_one,mul_sum]; congr 1
      apply sum_congr rfl; intro j _; rw [az,az]; ring
    have rowEq : A*B=1 ↔ (∀ a b,a≠b → K a b=0) ∧ ∀ a,w a=1/K a a := by
      constructor
      · intro h; have diag a : w a=1/K a a := (eq_div_iff (pk a).ne').mpr (by rw [←row,h]; simp)
        refine ⟨fun a b ne => ?_,diag⟩; have e : w b*K a b=0 := by rw [←row,h,one_apply_ne ne]
        exact (mul_eq_zero.mp e).resolve_left ((diag b) ▸ (one_div_pos.mpr (pk b)).ne')
      · rintro ⟨off,diag⟩; ext a b; rw [row,diag]; by_cases e : a=b
        · subst b; simp [(pk a).ne']
        · rw [off _ _ e,mul_zero,one_apply_ne e]
    let m := fun i => ∑ a,w a*X a i
    let m₂ := fun i j => ∑ a,w a*(X a i*X a j)
    have gram₀ : (B*A) 0 0=∑ a,w a := by
      rw [Matrix.mul_apply]; apply sum_congr rfl; intro a _; change w a*1*1=w a; ring
    have gram₁ i (sw : (∑ a,w a)=1) : (B*A) 0 i.succ=(m i-p i)/σ i := by
      rw [Matrix.mul_apply]; change (∑ a,w a*1*z a i)=_; simp only [mul_one]; dsimp only [z,m]
      simp_rw [←mul_div_assoc,mul_sub,←sum_div,sum_sub_distrib,←sum_mul,sw,one_mul]
    have sym i j : (B*A) i j=(B*A) j i := by
      rw [Matrix.mul_apply,Matrix.mul_apply]; apply sum_congr rfl; intro a _; dsimp only [B]; ring
    have gram₂ i j (sw : (∑ a,w a)=1) (mean : ∀ i,m i=p i) :
        (B*A) i.succ j.succ=(m₂ i j-p i*p j)/(σ i*σ j) := by
      have cell a : B i.succ a*A a j.succ =
          (w a*(X a i*X a j)-(w a*X a i)*p j-(w a*X a j)*p i+w a*(p i*p j))/(σ i*σ j) := by
        change (w a*z a i)*z a j=_; dsimp only [z]; ring
      rw [Matrix.mul_apply,sum_congr rfl (fun a _ => cell a),←sum_div,sum_add_distrib,
        sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_mul,←sum_mul,sw]
      change (m₂ i j-m i*p j-m j*p i+1*(p i*p j))/_=_; rw [mean,mean]; ring
    rw [←rowEq,←Matrix.mul_eq_one_comm_of_equiv (A := B) (B := A) (Equiv.refl _)]; constructor
    · rintro ⟨_,sw,mean,joint⟩
      change ∀ j,m j=p j at mean; change ∀ i j,i≠j → m₂ i j=p i*p j at joint
      ext i j; refine Fin.cases ?_ (fun k => ?_) i
      · refine Fin.cases ?_ (fun l => ?_) j
        · rw [gram₀,sw,one_apply_eq]
        · rw [gram₁ _ sw,mean,sub_self,zero_div,one_apply_ne (Fin.succ_ne_zero l).symm]
      · refine Fin.cases ?_ (fun l => ?_) j
        · rw [sym,gram₁ _ sw,mean,sub_self,zero_div,one_apply_ne (Fin.succ_ne_zero k)]
        · rw [gram₂ _ _ sw mean]; by_cases e : k=l
          · subst l
            have diag : m₂ k k=p k := by
              change (∑ a,w a*(X a k*X a k))=p k; simp only [xx]; exact mean k
            rw [diag,one_apply_eq]; apply (div_eq_iff (mul_pos (sd _) (sd _)).ne').mpr
            nlinarith only [ss k]
          · rw [joint _ _ e,sub_self,zero_div,one_apply_ne ((Fin.succ_injective _).ne e)]
    · intro h; have sw : (∑ a,w a)=1 := by rw [←gram₀,h,one_apply_eq]
      have mean j : m j=p j := by
        have e := gram₁ j sw; rw [h,one_apply_ne (Fin.succ_ne_zero j).symm] at e
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sd j).ne')
      have eq := rowEq.mp ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h)
      refine ⟨fun a => (eq.2 a) ▸ one_div_pos.mpr (pk a),sw,mean,fun i j ne => ?_⟩
      have e := gram₂ i j sw mean; rw [h,one_apply_ne ((Fin.succ_injective _).ne ne)] at e
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (mul_pos (sd i) (sd j)).ne')
  exact ⟨char,⟨fun ⟨w,h⟩ => ((char w).mp h).1,fun h => ⟨_,(char _).mpr ⟨h,fun _ => rfl⟩⟩⟩⟩

end MathlibExt.Probability
