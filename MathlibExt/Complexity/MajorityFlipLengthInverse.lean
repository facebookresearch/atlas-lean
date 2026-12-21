/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Three unsigned majority-change readings identify an unrecorded starting panel size.**
Start with $2k+1$ iid binary votes with common probability $0<p<1$ of a positive vote, $k\ge2$.
Add two fresh votes of the same bias;
read whether majority changes in either direction. A common positive gain scales
these change probabilities at three successive starting sizes. The readings identify
the size and gain, and identify the bias up to complement. They remain informative at
the fair coin. No frequencies of positive verdicts or signed changes are supplied.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, defines the odd majority rule. The starting-size
inverse for unlabelled changes on panel expansion is proved here. -/
theorem majority_flip_length_inverse (n m : ℕ) (p q a b : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (pa : 0 < a) (pb : 0 < b) :
    let h := fun j (p a : ℝ) => a*((2*j+1).choose j : ℝ)*
      (p^j*(1-p)^(j+1)*p^2+p^(j+1)*(1-p)^j*(1-p)^2)
    let R := fun k p a => (h (k+2) p a,h (k+3) p a,h (k+4) p a)
    R n p a=R m q b ↔ n=m ∧ a=b ∧ (p=q ∨ p=1-q) := by
  intro h R; let c := fun k : ℕ => ((2*k+1).choose k : ℝ)
  have cp k : 0<c k := by dsimp [c]; exact_mod_cast Nat.choose_pos (by omega : k≤2*k+1)
  have step k : c (k+1)*((k:ℝ)+2)=2*(2*(k:ℝ)+3)*c k := by
    have h₁ := Nat.choose_mul_succ_eq (2*k+2) (k+1)
    have s : (2*k+1).choose (k+1)=(2*k+1).choose k := by
      rw [←Nat.choose_symm (by omega : k≤2*k+1)]; congr 1; omega
    have h₂ : (2*k+2).choose (k+1)=2*(2*k+1).choose k := by rw [Nat.choose_succ_succ,s]; omega
    rw [h₂,show 2*k+2+1-(k+1)=k+2 by omega] at h₁
    dsimp only [c]; rw [show 2*(k+1)+1=2*k+2+1 by omega]
    exact_mod_cast (by nlinarith only [h₁] :
      (2*k+2+1).choose (k+1)*(k+2)=2*(2*k+3)*(2*k+1).choose k)
  let v := fun p : ℝ => p*(1-p)
  have form j p a : h j p a=a*c j*(v p)^(j+1) := by
    dsimp only [h,c,v]; rw [mul_pow,pow_succ p j,pow_succ (1-p) j]; ring
  have pos j t z (p : t∈Ioo (0:ℝ) 1) (pa : 0<z) : 0<h j t z := by
    rw [form]; exact mul_pos (mul_pos pa (cp _)) (pow_pos (mul_pos p.1 (sub_pos.mpr p.2)) _)
  let d := fun k : ℕ => 2*(2*(k:ℝ)+3)/((k:ℝ)+2)
  have ratio k t z (ht : t∈Ioo (0:ℝ) 1) (pz : 0<z) : h (k+1) t z/h k t z=d k*v t := by
    apply (div_eq_iff (pos _ _ _ ht pz).ne').mpr; rw [form,form,pow_succ (v t) (k+1)]
    have coeff : c (k+1)=d k*c k := by
      dsimp only [d]; field_simp; linear_combination step k
    rw [coeff]; ring
  have rel k : d (k+1)/d k=1+1/(((k:ℝ)+3)*(2*k+3)) := by dsimp only [d]; push_cast; field_simp; ring
  constructor
  · intro eq; dsimp only [R] at eq; simp only [Prod.mk.injEq] at eq; obtain ⟨f,g,h'⟩ := eq
    have eq1 : d (n+2)*v p=d (m+2)*v q := by rw [←ratio _ _ _ hp pa,←ratio _ _ _ hq pb,f,g]
    have eq2 : d (n+3)*v p=d (m+3)*v q := by rw [←ratio _ _ _ hp pa,←ratio _ _ _ hq pb,g,h']
    have vp : 0<v p := mul_pos hp.1 (sub_pos.mpr hp.2); have vq := mul_pos hq.1 (sub_pos.mpr hq.2)
    have same : d (n+3)/d (n+2)=d (m+3)/d (m+2) := by
      rw [←mul_div_mul_right _ _ vp.ne',eq2,eq1,mul_div_mul_right _ _ vq.ne']
    rw [rel (n+2),rel (m+2)] at same; push_cast at same
    have eq := add_left_cancel same; simp only [one_div,inv_inj] at eq
    have factor : ((n:ℝ)-m)*(2*n+2*m+17)=0 := by linear_combination eq
    have nm : n=m := by
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (by positivity))
    subst m; have pd : 0<d (n+2) := by dsimp [d]; positivity
    have e := mul_left_cancel₀ pd.ne' eq1
    have roots : (p-q)*(p-(1-q))=0 := by dsimp only [v] at e; linear_combination -e
    rw [form,form,e] at f; have gain := mul_right_cancel₀ (pow_pos (show 0<v q from vq) _).ne' f
    exact ⟨rfl,mul_right_cancel₀ (cp _).ne' gain,by
      rcases mul_eq_zero.mp roots with s|s <;>
        first | exact Or.inl (sub_eq_zero.mp s) | exact Or.inr (sub_eq_zero.mp s)⟩
  · rintro ⟨rfl,rfl,e|e⟩; · rw [e]
    dsimp only [R]; simp_rw [form,e,show v (1-q)=v q by dsimp [v]; ring]

end MathlibExt.Probability
