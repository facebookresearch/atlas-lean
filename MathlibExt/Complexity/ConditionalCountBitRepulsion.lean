/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

private noncomputable def layer (L : List ℝ) : ℤ → ℝ :=
  L.foldr (fun t f i => f i+t*f (i-1)) (fun i => if i=0 then 1 else 0)

private lemma minors (L : List ℝ) (positive : ∀ t ∈ L, 0 < t) :
    (∀ i,0≤layer L i) ∧
    (∀ i j : ℤ,i ≤ j → layer L (i-1)*layer L (j+1)≤layer L i*layer L j) ∧
    ∀ i : ℤ,0 ≤ i → i ≤ (L.length : ℤ) → layer L (i-1)*layer L (i+1)<layer L i*layer L i := by
  induction L with
  | nil =>
    simp only [layer,List.foldr_nil,List.length_nil,Nat.cast_zero]
    refine ⟨fun i => by split_ifs <;> norm_num,?_,?_⟩
    · intro i j le; split_ifs <;> norm_num <;> omega
    · intro i hi le; have := le_antisymm le hi; subst i; norm_num
  | cons t L ih =>
    have pt := positive t (by simp)
    obtain ⟨nn,weak,strict⟩ := ih (fun u hu => positive u (by simp [hu]))
    let f := layer L
    have step i : layer (t::L) i=f i+t*f (i-1) := rfl
    have expand i j : layer (t::L) i*layer (t::L) j-layer (t::L) (i-1)*layer (t::L) (j+1)=
        (f i*f j-f (i-1)*f (j+1))+t*(f i*f (j-1)-f (i-2)*f (j+1))+
          t^2*(f (i-1)*f (j-1)-f (i-2)*f j) := by
      simp_rw [step]; rw [show i-1-1=i-2 by omega,show j+1-1=j by omega]; ring
    have cross i j (le : i ≤ j) : 0≤f i*f (j-1)-f (i-2)*f (j+1) := by
      have lower := weak (i-1) j (by omega); rw [show i-1-1=i-2 by omega] at lower
      rcases lt_or_eq_of_le le with lt|eq
      · have upper := weak i (j-1) (by omega); rw [show j-1+1=j by omega] at upper
        exact sub_nonneg.mpr (lower.trans upper)
      · subst j; dsimp only [f]; rw [mul_comm (layer L i)]; exact sub_nonneg.mpr lower
    have shifted i j (le : i ≤ j) : 0≤f (i-1)*f (j-1)-f (i-2)*f j := by
      have z := weak (i-1) (j-1) (by omega)
      simpa only [show i-1-1=i-2 by omega, show j-1+1=j by omega]
        using sub_nonneg.mpr z
    refine ⟨fun i => by rw [step]; exact add_nonneg (nn _) (mul_nonneg pt.le (nn _)),?_,?_⟩
    · intro i j le; apply sub_nonneg.mp; rw [expand]
      exact add_nonneg (add_nonneg (sub_nonneg.mpr (weak i j le)) (mul_nonneg pt.le (cross i j le)))
        (mul_nonneg (sq_nonneg _) (shifted i j le))
    · intro i lo hi; apply sub_pos.mp; rw [expand]; by_cases small : i ≤ (L.length : ℤ)
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (sub_pos.mpr (strict i lo small))
            (mul_nonneg pt.le (cross i i le_rfl)))
          (mul_nonneg (sq_nonneg _) (shifted i i le_rfl))
      · have endpt : i=(L.length:ℤ)+1 := by
          simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hi; omega
        have z := strict (i-1) (by omega) (by omega)
        rw [show i-1-1=i-2 by omega,show i-1+1=i by omega] at z
        exact add_pos_of_nonneg_of_pos
          (add_nonneg (sub_nonneg.mpr (weak i i le_rfl))
            (mul_nonneg pt.le (cross i i le_rfl)))
          (mul_pos (sq_pos_of_pos pt) (sub_pos.mpr z))

/-- **Conditioning independent bits on any interior count makes each pair negatively correlated.**
Two distinguished bits have positive odds $u,v$; the other independent bits have positive
odds $t_i$. Let $e_j$ be the coefficient of $X^j$ in $\prod_i(1+t_i X)$, zero outside the
polynomial degrees. Given total count $j+1$ with $0\le j\le n$ for $n$ other bits, the four
conditional masses are proportional to $e_{j+1},u e_j,v e_j,uv e_{j-1}$. The covariance is
$uv(e_{j-1}e_{j+1}-e_j^2)/Z^2<0$, where $Z$ is the sum of those four unnormalized masses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, considers the count layers of bit strings. For
independent bits of arbitrary positive finite odds, the strict pairwise negative covariance
induced by each nontrivial fixed count, with the exact two-by-two determinant formula, is proved
here. -/
theorem conditional_count_bit_repulsion (L : List ℝ) (positive : ∀ t ∈ L, 0 < t)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (j : ℕ) (bound : j ≤ L.length) :
    let e := L.foldr (fun t (f : ℤ → ℝ) i => f i+t*f (i-1)) (fun i => if i=0 then 1 else 0)
    let a := e (j+1); let b := u*e j; let c := v*e j; let d := u*v*e ((j:ℤ)-1)
    let Z := a+b+c+d; let cov := d/Z-((b+d)/Z)*((c+d)/Z)
    0<Z ∧ cov=u*v*(e ((j:ℤ)-1)*e (j+1)-(e j)^2)/Z^2 ∧ cov<0 := by
  classical
  intro e a b c d Z cov
  obtain ⟨nn,_,gap⟩ := minors L positive
  have strict : e ((j:ℤ)-1)*e (j+1)<e j*e j := gap j (by positivity) (by exact_mod_cast bound)
  have base : 0<e j := by
    refine lt_of_le_of_ne (nn _) (fun zero => ?_); rw [←zero,mul_zero] at strict
    exact (not_lt_of_ge (mul_nonneg (nn _) (nn _))) strict
  have den : 0<Z := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (nn _) (mul_pos hu base)) (mul_nonneg hv.le base.le))
    (mul_nonneg (mul_nonneg hu.le hv.le) (nn _))
  have eq : cov=u*v*(e ((j:ℤ)-1)*e (j+1)-(e j)^2)/Z^2 := by
    dsimp only [cov]; field_simp [den.ne']; dsimp only [Z,a,b,c,d]; ring
  exact ⟨den,eq,eq ▸ div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hu hv)
    (sub_neg.mpr (by simpa only [sq] using strict))) (sq_pos_of_pos den)⟩

end MathlibExt.Probability
