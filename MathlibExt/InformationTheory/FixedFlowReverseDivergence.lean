/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

private lemma flux_slack (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x*(log x-log y)-x+y ∧ (x*(log x-log y)-x+y=0 ↔ x=y) := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [hy.le,hy.ne,hy.ne']
  · have e : x*(log x-log y)-x+y = x*(y/x-1-log (y/x)) := by
      rw [log_div hy.ne' h.ne']; field_simp; ring
    rw [e]; refine ⟨mul_nonneg h.le (sub_nonneg.mpr (log_le_sub_one_of_pos (div_pos hy h))),⟨?_,?_⟩⟩
    · intro z; by_contra ne; have d : y/x≠1 := fun eq => ne ((div_eq_one_iff_eq h.ne').mp eq).symm
      exact (mul_pos h (sub_pos.mpr (log_lt_sub_one_of_pos (div_pos hy h) d))).ne' z
    · rintro rfl; simp [h.ne']

/-- **Reverse-divergence projection onto reversible flows of prescribed marginal.**
For a positive directed edge law $P$ and positive site multipliers $u$, form the symmetric
array $X_{ij}=u_i u_j\sqrt{P_{ij}P_{ji}}$. For symmetric competitors $Y$ with prescribed
row masses $m$, the generalized divergence to $P$ splits into generalized divergence to $X$ plus
$2\sum_i m_i\log u_i+1-\sum_{ij}X_{ij}$. This is a lower bound even if $X$ has the wrong
margins. If $X$ has the requested margins, it is the unique minimizing reversible flow;
competitors may have zero entries. Existence of scaling multipliers is not assumed in
the bound or asserted by the optimality certificate.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.2, pp. 24–25 (divergence inequality), and §15.6, Proposition 15.14 and
identity (15.33), p. 308, which give the tilting certificate and the divergence gap for linear
constraint families such as this one.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fixed_flow_reverse_divergence {I : Type*} [Fintype I] (p : I → I → ℝ)
    (m u : I → ℝ) (hp : ∀ i j, 0 < p i j) (hu : ∀ i, 0 < u i) (total : ∑ i, ∑ j, p i j = 1) :
    let X := fun i j => u i*u j*sqrt (p i j*p j i)
    let D := fun a b : I → I → ℝ => ∑ i,∑ j,(a i j*(log (a i j)-log (b i j))-a i j+b i j)
    let ok := fun a : I → I → ℝ => (∀ i j,0≤a i j ∧ a i j=a j i) ∧ ∀ i, (∑ j,a i j)=m i
    let B := 2*(∑ i,m i*log (u i))+1-(∑ i,∑ j,X i j)
    (∀ y,ok y → D y p=B+D y X ∧ B≤D y p ∧ (D y p=B ↔ y=X)) ∧
      ((∀ i,(∑ j,X i j)=m i) → IsLeast {v | ∃ y,ok y ∧ D y p=v} B) := by
  intro X D ok B
  have xp i j : 0<X i j :=
    mul_pos (mul_pos (hu i) (hu j)) (sqrt_pos.mpr (mul_pos (hp i j) (hp j i)))
  have lx i j : log (X i j)=log (u i)+log (u j)+(log (p i j)+log (p j i))/2 := by
    dsimp only [X]
    rw [log_mul (mul_pos (hu i) (hu j)).ne' (sqrt_pos.mpr (mul_pos (hp i j) (hp j i))).ne',
      log_mul (hu i).ne' (hu j).ne',log_sqrt (mul_nonneg (hp i j).le (hp j i).le),
      log_mul (hp i j).ne' (hp j i).ne']
  have cert y (hy : ok y) : D y p=B+D y X ∧ B≤D y p ∧ (D y p=B ↔ y=X) := by
    have swap (g : I → I → ℝ) : (∑ i,∑ j,y i j*g j i) = ∑ i,∑ j,y i j*g i j := by
      rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      rw [(hy.1 j i).2]
    have row : (∑ i,∑ j,y i j*log (u i))=∑ i,m i*log (u i) := by simp_rw [←sum_mul,hy.2]
    have col := swap (fun i _ => log (u i)); have tr := swap (fun i j => log (p i j))
    have pt i j : (y i j*(log (y i j)-log (p i j))-y i j+p i j)-
        (y i j*(log (y i j)-log (X i j))-y i j+X i j)=
        y i j*log (u i)+y i j*log (u j)+
        (1/2)*(y i j*log (p j i)-y i j*log (p i j))+p i j-X i j := by
      rw [lx]; ring
    have delta := sum_congr (rfl : (univ:Finset I)=univ) fun i _ =>
      sum_congr (rfl : (univ:Finset I)=univ) fun j _ => pt i j
    simp_rw [sum_sub_distrib,sum_add_distrib,←mul_sum] at delta
    have id : D y p=B+D y X := by
      dsimp only [D,B]; simp_rw [sum_add_distrib,sum_sub_distrib] at delta ⊢
      linarith only [delta,row,col,tr,total]
    have nn i j := flux_slack _ _ (hy.1 i j).1 (xp i j)
    have z : 0≤D y X := sum_nonneg fun i _ => sum_nonneg fun j _ => (nn i j).1
    refine ⟨id,by linarith,⟨?_,?_⟩⟩
    · intro tie; have eq : D y X=0 := by linarith
      funext i j
      have v := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => (nn i j).1)).mp eq i
        (mem_univ _)
      exact (nn i j).2.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => (nn i j).1)).mp v j (mem_univ _))
    · rintro rfl; have eq : D X X=0 := by simp [D]
      linarith
  refine ⟨cert,?_⟩; intro row
  have good : ok X := ⟨fun i j => ⟨(xp i j).le,by
    dsimp only [X]; rw [mul_comm (p i j),mul_comm (u i) (u j)]⟩,row⟩
  exact ⟨⟨X,good,(cert X good).2.2.mpr rfl⟩,fun _ ⟨y,h,e⟩ => e ▸ (cert y h).2.1⟩

end InformationTheory
