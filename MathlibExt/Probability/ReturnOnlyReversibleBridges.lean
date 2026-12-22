/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Reversible kernels from return-only middle sites

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, pp. 35–37; §4.3.2, squaring walks, pp. 105–106. Vadhan composes ordinary
walk transitions. The sufficiency of return-only conditional midpoint data under reversibility is
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReturnOnlyReversibleBridges
open Finset

/-- **Conditional middle site given that two transitions return to the start.** For
origin $i$ and intermediate site $j$, divide the two-edge return weight through $j$ by
the sum over all possible intermediates. The instrument does not report this row total.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, pp. 35–37; §4.3.2, squaring walks, pp. 105–106. Vadhan composes finite
walk transitions. This restricted conditional middle-site readout is defined here. -/
noncomputable def bridge {I : Type*} [Fintype I] (P : I → I → ℝ) (i j : I) :=
  P i j*P j i/(∑ k,P i k*P k i)

private theorem constant {I : Type*} [Fintype I] [Nonempty I] (P : I → I → ℝ) (h : I → ℝ) (c : ℝ)
    (pp : ∀ i j, 0 < P i j) (ph : ∀ i, 0 < h i) (pc : 0 < c) (row : ∀ i, (∑ j, P i j) = 1)
    (avg : ∀ i, h i = c * ∑ j, P i j * h j) : ∀ i j,h i=h j := by
  obtain ⟨u,_,lo⟩ := exists_min_image univ h univ_nonempty
  obtain ⟨v,_,hi⟩ := exists_max_image univ h univ_nonempty
  have avgLo : h u ≤ ∑ j,P u j*h j := by
    calc h u = ∑ j,P u j*h u := by rw [← sum_mul,row,one_mul]
         _ ≤ _ := sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (lo j (mem_univ _)) (pp u j).le)
  have avgHi : (∑ j,P v j*h j) ≤ h v := by
    calc _ ≤ ∑ j,P v j*h v :=
           sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (pp v j).le)
         _ = h v := by rw [← sum_mul,row,one_mul]
  have le := mul_le_mul_of_nonneg_left avgLo pc.le; rw [← avg] at le
  have ge := mul_le_mul_of_nonneg_left avgHi pc.le; rw [← avg] at ge
  have ce : c=1 := by
    apply le_antisymm
    · exact (mul_le_mul_iff_left₀ (ph u)).mp (by simpa only [one_mul] using le)
    · exact (mul_le_mul_iff_left₀ (ph v)).mp (by simpa only [one_mul] using ge)
  have gap : (∑ j,P u j*(h j-h u))=0 := by
    simp_rw [mul_sub]; rw [sum_sub_distrib,← sum_mul,row,one_mul]
    have a := avg u; rw [ce,one_mul] at a; linarith
  have nn k : 0 ≤ P u k*(h k-h u) := mul_nonneg (pp u k).le (sub_nonneg.mpr (lo k (mem_univ _)))
  have all j := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ nn k)).mp gap j (mem_univ _)
  have eq j := sub_eq_zero.mp ((mul_eq_zero.mp (all j)).resolve_left (pp u j).ne')
  exact fun i j ↦ (eq i).trans (eq j).symm

/-- **Return-only bridges determine a strictly positive reversible stochastic kernel.**
Suppose both finite walk tables are strictly positive, have unit row sums, and each
satisfies detailed balance for some positive weights. The two reversible measures need
not be the same or known. Equality of all conditional middle-site laws on paths returning
to their own start is equivalent to equality of the walks. No off-diagonal endpoint
bridges or observed probabilities of the conditioning events are required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, pp. 35–37; §4.3.2, squaring walks, pp. 105–106. Vadhan represents walks
by transition tables. Identification using only return-conditioned midpoints under reversibility
is proved here. -/
theorem identify {I : Type*} [Fintype I] (o : I) (P Q : I → I → ℝ) (u v : I → ℝ)
    (pp : ∀ i j, 0 < P i j) (pq : ∀ i j, 0 < Q i j) (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i)
    (p1 : ∀ i, (∑ j, P i j) = 1) (q1 : ∀ i, (∑ j, Q i j) = 1)
    (pRev : ∀ i j, u i * P i j = u j * P j i) (qRev : ∀ i j, v i * Q i j = v j * Q j i) :
    (∀ i j,bridge P i j=bridge Q i j) ↔ P=Q := by
  let _ : Nonempty I := ⟨o⟩
  constructor
  · intro obs; let A := fun i ↦ ∑ j,P i j*P j i; let B := fun i ↦ ∑ j,Q i j*Q j i
    have a i : 0<A i := sum_pos (fun j _ ↦ mul_pos (pp i j) (pp j i)) univ_nonempty
    have b i : 0<B i := sum_pos (fun j _ ↦ mul_pos (pq i j) (pq j i)) univ_nonempty
    let scale := fun i ↦ B i/A i; let r := fun i j ↦ Q i j/P i j
    have prod i j : r i j*r j i=scale i := by
      have k := (div_eq_div_iff (a i).ne' (b i).ne').mp (obs i j)
      dsimp [r,scale]; field_simp [(pp i j).ne',(pp j i).ne',(a i).ne']; linear_combination -k
    have sc i : scale i=scale o := by rw [← prod i o,mul_comm,prod]
    let h := fun i ↦ Real.sqrt (v i/u i); let c := Real.sqrt (scale o)
    have ph i : 0<h i := Real.sqrt_pos.mpr (div_pos (pv i) (pu i))
    have pc : 0<c := Real.sqrt_pos.mpr (div_pos (b o) (a o))
    have hs i : (h i)^2*u i=v i := by
      rw [show (h i)^2=v i/u i from Real.sq_sqrt (div_pos (pv i) (pu i)).le,
        div_mul_cancel₀ _ (pu i).ne']
    have cs : c^2=scale o := Real.sq_sqrt (div_pos (b o) (a o)).le
    have balance i j : (h i)^2*r i j=(h j)^2*r j i := by
      dsimp only [r]; field_simp [(pp i j).ne',(pp j i).ne'];
      apply mul_right_cancel₀ (mul_ne_zero (pu i).ne' (pu j).ne')
      linear_combination P j i*u j*qRev i j-Q j i*u j*(h j)^2*pRev i j+
        Q i j*P j i*u j*hs i-Q j i*P j i*u j*hs j
    have turn i j : Q i j*h i=c*(P i j*h j) := by
      have z := prod i j; rw [sc,← cs] at z; have k : (r i j*h i)^2=(c*h j)^2 := by
        linear_combination r i j*balance i j+(h j)^2*z
      have rp : 0<r i j := div_pos (pq i j) (pp i j)
      have eq : r i j*h i=c*h j := by nlinarith only [k,mul_pos rp (ph i),mul_pos pc (ph j)]
      dsimp only [r] at eq; field_simp [(pp i j).ne'] at eq; linear_combination eq
    have avg i : h i=c*∑ j,P i j*h j := by
      rw [mul_sum,← sum_congr rfl (fun j _ ↦ turn i j),← sum_mul,q1,one_mul]
    have const := constant P h c pp ph pc p1 avg
    have ce : c=1 := by
      have z := avg o
      have e := sum_congr (s₁ := univ) rfl (fun j _ ↦ congrArg (P o j * ·) (const j o))
      rw [e,← sum_mul,p1,one_mul] at z
      apply mul_right_cancel₀ (ph o).ne'; linear_combination -z
    funext i j; apply mul_right_cancel₀ (ph i).ne'; have z := turn i j
    rw [ce,one_mul,const j i] at z; exact z.symm
  · rintro rfl _ _; rfl

end MathlibExt.Probability.ReturnOnlyReversibleBridges
