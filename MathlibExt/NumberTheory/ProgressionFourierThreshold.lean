/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.Combinatorics.Additive.GowersNorm
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# A Fourier threshold for a nonconstant three-term progression

Split off the trivial character in the existing Fourier expansion of the progression count.
For odd order, doubling permutes the characters. Plancherel bounds the remaining sum by
the largest nontrivial Fourier coefficient times the size factor of the set.

## References

* A. Granville and Z. Rudnick, *Uniform Distribution*, Proposition 3.1, pp. 9–10,
  <https://dms.umontreal.ca/~andrew/PDF/UniDistn.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset
open MathlibExt.Combinatorics.Additive.GowersNorm
open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted

private lemma cast_energy {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    ((∑ i, ‖g i‖^2 : ℝ) : ℂ) = ∑ i, star (g i) * g i := by
  push_cast; exact sum_congr rfl fun i _ ↦ by rw [← Complex.conj_mul',Complex.star_def]

/-- **A Fourier threshold for a nonconstant arithmetic progression.**
Let $N>1$ be odd and $A$ a subset of the residues modulo $N$. For each complex additive
character $\chi$ write $F(\chi)=\sum_{a\in A}\chi(a)$, with no normalization. If every
nontrivial character satisfies $|F(\chi)|<|A|^2/N-1$, then $A$ contains three terms
$x,x+r,x+2r$ with nonzero common difference $r$. Since $N$ is odd the terms are distinct.

Source: A. Granville and Z. Rudnick, *Uniform Distribution*, Proposition 3.1, pp. 9–10,
<https://dms.umontreal.ca/~andrew/PDF/UniDistn.pdf>. -/
public theorem progression_of_fourier_threshold {N : ℕ} (hN : 1 < N) (hodd : Odd N)
    (A : Finset (ZMod N))
    (h : ∀ χ : AddChar (ZMod N) ℂ, χ ≠ 1 → ‖∑ x ∈ A, χ x‖ < (A.card : ℝ)^2/N - 1) :
    ∃ x ∈ A, ∃ r : ZMod N, r ≠ 0 ∧ x+r ∈ A ∧ x+2 • r ∈ A := by
  classical
  have : NeZero N := ⟨by omega⟩
  let G := ZMod N
  let f := fun x : ZMod N ↦ if x ∈ A then (1:ℂ) else 0
  let F := dftFun f
  have hf (χ : AddChar G ℂ) : F χ = ∑ x ∈ A, χ x := by
    simp [F,dftFun,f,mul_ite,Finset.sum_ite_mem]
  have h1 : F 1 = (A.card : ℂ) := by simp [hf]
  have nc : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have nr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hg : Fintype.card (AddChar G ℂ) = N := by simp [G]
  have hdual : (Nat.card (AddChar G ℂ)).Coprime 2 := by
    rw [Nat.card_eq_fintype_card,hg]; exact Nat.coprime_two_right.mpr hodd
  let e : AddChar G ℂ ≃ AddChar G ℂ := (Equiv.inv _).trans (powCoprime hdual)
  have he (χ : AddChar G ℂ) : e χ = χ⁻¹^2 := rfl
  have he1 : e 1 = 1 := by simp [he]
  let S : Finset (AddChar G ℂ) := univ.erase 1
  have sN : S.Nonempty := by
    obtain ⟨ψ,hψ⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hg]; exact hN) (1 : AddChar G ℂ)
    exact ⟨ψ,by simp [S,hψ]⟩
  obtain ⟨ψ,hψ,hmax⟩ := S.exists_max_image (fun χ ↦ ‖F χ‖) sN
  let M := ‖F ψ‖
  have hm : M < (A.card : ℝ)^2/N-1 := by
    dsimp only [M]; rw [hf]; exact h ψ (mem_erase.mp hψ).1
  have hm0 : 0 ≤ M := norm_nonneg _
  have ha : 0 < (A.card : ℝ) := by
    have hpos : 0 < (A.card : ℝ)^2/N := by linarith
    by_contra! hh; have hz : (A.card : ℝ) = 0 := le_antisymm hh (by positivity)
    rw [hz] at hpos; norm_num at hpos
  have energy : ∑ χ : AddChar G ℂ, ‖F χ‖^2 = (N:ℝ)*A.card := by
    have E := dft_plancherel f f
    change (∑ x, star (f x)*f x) = _ * ∑ χ, star (F χ)*F χ at E
    rw [← cast_energy,← cast_energy] at E
    have small : ∑ x : ZMod N, ‖f x‖^2 = (A.card : ℝ) := by simp [f,apply_ite,ite_pow]
    rw [small,ZMod.card] at E
    have eq := congrArg (fun z : ℂ ↦ (N : ℂ)*z) E
    simp only [← mul_assoc,mul_inv_cancel₀ nc,one_mul] at eq
    exact_mod_cast eq.symm
  by_contra! hno
  have ht (x r : ZMod N) : f x * f (x+r) * f (x+2 • r) = if r=0 then f x else 0 := by
    by_cases hr : r=0
    · subst r; by_cases hx : x ∈ A <;> simp [f,hx]
    by_cases hx : x ∈ A
    · by_cases hy : x+r ∈ A
      · have hz : x+2 • r ∉ A := hno x hx r hr hy
        simp only [f,ite_eq_left hx,ite_eq_left hy,ite_eq_right hz,ite_eq_right hr,
          mul_one,mul_zero]
      · simp [f,hy,hr]
    · simp [f,hx,hr]
  have hc : (N : ℂ)^3 * apCountThree f f f = (N : ℂ)*A.card := by
    simp only [apCountThree,Fintype.expect_eq_sum_div_card,ht,Finset.sum_ite_eq',mem_univ,
      ite_true,ZMod.card,← Finset.sum_div]
    have hf0 : ∑ x, f x = (A.card : ℂ) := by simp [f]
    rw [hf0]; field_simp
  let term := fun χ : AddChar G ℂ ↦ F χ * F (e χ) * F χ
  have total : ∑ χ, term χ = (N:ℂ)*A.card := by
    simpa [term,he,F,ZMod.card,hc] using (card_pow_three_mul_apCountThree f f f).symm
  have main : term 1 = (A.card : ℂ)^3 := by simp [term,he1,h1]; ring
  have err : ∑ χ ∈ S, term χ = (N : ℂ)*A.card-(A.card : ℂ)^3 := by
    have H := sum_erase_add univ term (mem_univ (1 : AddChar G ℂ))
    rw [total,main] at H; exact eq_sub_of_add_eq H
  have bound : ‖∑ χ ∈ S, term χ‖ ≤ M*((N:ℝ)*A.card) := by
    calc _ ≤ ∑ χ ∈ S, ‖term χ‖ := norm_sum_le _ _
         _ ≤ ∑ χ ∈ S, M*‖F χ‖^2 := by
            apply sum_le_sum; intro χ hχ
            have hh : e χ ∈ S := by
              apply mem_erase.mpr; refine ⟨?_,mem_univ _⟩
              exact fun H ↦ (mem_erase.mp hχ).1 (e.injective (H.trans he1.symm))
            simp only [term,norm_mul]; nlinarith [mul_nonneg (sq_nonneg ‖F χ‖)
              (sub_nonneg.mpr (hmax _ hh))]
         _ ≤ ∑ χ, M*‖F χ‖^2 :=
           sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
         _ = _ := by rw [← mul_sum,energy]
  have cast_err : (N : ℂ)*A.card-(A.card : ℂ)^3 =
      (((N : ℝ)*A.card-(A.card : ℝ)^3 : ℝ) : ℂ) := by push_cast; rfl
  rw [err,cast_err,Complex.norm_real,Real.norm_eq_abs] at bound
  have hneg := neg_le_abs ((N:ℝ)*A.card-(A.card:ℝ)^3)
  have hh := (lt_div_iff₀ nr).mp (show M+1 < (A.card:ℝ)^2/N by linarith)
  nlinarith [mul_lt_mul_of_pos_right hh ha]

end MathlibExt.NumberTheory
