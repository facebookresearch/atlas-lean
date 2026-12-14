/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sparse transition stability from anchored triangle odds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan bounds powers of regular walk tables. The
stability bound from noisy normalized return triangles is local.
-/

@[expose] public section

namespace MathlibExt.Probability.AnchoredTriangleNoise
open Finset

/-- **Noisy three-step return odds control every transition, even away from the anchor.**
Take two stochastic tables on the same finite state set with anchor $o$. The reference
has at least one absent transition. From $o$ both
can reach every state in one step and every state can return in one step; in the reference
table the return probabilities are at least $d>0$. For each ordered pair $i,j$, compare
the probability of the route $(o,i,j,o)$ to that of $(o,o,j,o)$ in the same table.
Suppose the resulting odds in the two tables differ by at most a multiplicative factor
$b≥1$ in either direction (zeros are permitted). If $1/b^2>1-d$, every transition
probability in either table is at most $b^2(b^2-1+d)/(1/b^2-1+d)$ times its counterpart.
At least one edge is absent from both tables. No lower bound on nonanchor edges,
stationary data, reversibility or absolute loop
frequencies are required. A recording gain shared by the two routes for a given $j$
does not affect their odds. At unit tolerance the factor equals one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies powers of random-walk transition
matrices. The entrywise stability estimate from anchored return odds is proved here. -/
theorem stability {I : Type*} [Fintype I] (o : I) (K H : I → I → ℝ) (b d : ℝ)
    (nn : ∀ i j, 0 ≤ K i j ∧ 0 ≤ H i j) (rows : ∀ i, (∑ j, K i j) = 1 ∧ (∑ j, H i j) = 1)
    (missing : ∃ u v, K u v = 0)
    (out : ∀ i, 0 < K o i ∧ 0 < H o i) (ret : ∀ i, d ≤ K i o ∧ 0 < H i o)
    (dp : 0 < d) (one : 1 ≤ b) (room : 1 - d < 1 / b ^ 2) :
    let odds := fun (P : I → I → ℝ) i j ↦ (P o i * P i j * P j o) / (P o o * P o j * P j o)
    (∀ i j, odds H i j ≤ b * odds K i j ∧ odds K i j ≤ b * odds H i j) →
    let c := b^2 * ((b^2-1+d)/(1/b^2-1+d))
    (∀ i j, H i j ≤ c*K i j ∧ K i j ≤ c*H i j) ∧ ∃ u v, K u v=0 ∧ H u v=0 := by
  classical
  intro odds data c
  let v := fun i ↦ H o i / K o i
  have vp (i) : 0 < v i := div_pos (out i).2 (out i).1
  have iden (i) : H o i = v i * K o i := (div_mul_cancel₀ _ (out i).1.ne').symm
  have bp : 0 < b := zero_lt_one.trans_le one
  have edge (i j) : H i j*v i ≤ b*v o*(K i j*v j) ∧ v o*(K i j*v j) ≤ b*(H i j*v i) := by
    obtain ⟨l,r⟩ := data i j
    have kr := dp.trans_le (ret j).1
    have hr := (ret j).2
    dsimp only [odds] at l r
    rw [show H o i*H i j*H j o/(H o o*H o j*H j o) =
      H o i*H i j/(H o o*H o j) by field_simp [hr.ne'],
        show K o i*K i j*K j o/(K o o*K o j*K j o) = K o i*K i j/(K o o*K o j) by
          field_simp [kr.ne']] at l r
    rw [iden i,iden j,iden o] at l r
    have pos := mul_pos (out o).1 (out j).1
    have pos' := mul_pos (mul_pos (vp o) (out o).1) (mul_pos (vp j) (out j).1)
    rw [mul_div_assoc',div_le_div_iff₀ pos' pos] at l
    rw [mul_div_assoc',div_le_div_iff₀ pos pos'] at r
    have pos2 := mul_pos (out i).1 pos
    constructor <;> apply (mul_le_mul_iff_left₀ pos2).mp <;> first | linarith only [l] |
        linarith only [r]
  let av := fun i ↦ ∑ j,K i j*v j
  have avBound (i) : v i ≤ b*v o*av i ∧ v o*av i ≤ b*v i := by
    have l := sum_le_sum (s := univ) (fun j _ ↦ (edge i j).1)
    have r := sum_le_sum (s := univ) (fun j _ ↦ (edge i j).2)
    simp only [←mul_sum,←sum_mul,(rows i).2,one_mul] at l r
    exact ⟨l,r⟩
  obtain ⟨hi,_,hhi⟩ := univ.exists_max_image v ⟨o,mem_univ _⟩
  obtain ⟨lo,_,hlo⟩ := univ.exists_min_image v ⟨o,mem_univ _⟩
  have hi' (j) := hhi j (mem_univ _); have lo' (j) := hlo j (mem_univ _)
  have mix (i) (u : I → ℝ) (pos : ∀ j,0≤u j) : d*u o ≤ ∑ j,K i j*u j :=
    (mul_le_mul_of_nonneg_right (ret i).1 (pos o)).trans
      (single_le_sum (fun j _ ↦ mul_nonneg (nn i j).1 (pos j)) (mem_univ o))
  have mx := mix hi (fun j ↦ v hi-v j) (fun j ↦ sub_nonneg.mpr (hi' j))
  have mn := mix lo (fun j ↦ v j-v lo) (fun j ↦ sub_nonneg.mpr (lo' j))
  simp only [mul_sub,sum_sub_distrib,←sum_mul,(rows hi).1,(rows lo).1,one_mul] at mx mn
  change d*v hi-d*v o ≤ v hi-av hi at mx
  change d*v o-d*v lo ≤ av lo-v lo at mn
  have am : av hi ≤ v hi := (sum_le_sum (s := univ) (fun j _ ↦ mul_le_mul_of_nonneg_left (hi'
      j) (nn hi j).1)).trans_eq (by rw [←sum_mul,(rows hi).1,one_mul])
  have al : v lo ≤ av lo := by
    calc v lo = ∑ j,K lo j*v lo := by rw [←sum_mul,(rows lo).1,one_mul]
         _ ≤ _ := sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (lo' j) (nn lo j).1)
  have vo : 1 ≤ b*v o := by
    apply (mul_le_mul_iff_left₀ (vp hi)).mp
    rw [one_mul]; exact (avBound hi).1.trans (mul_le_mul_of_nonneg_left am (mul_pos bp (vp o)).le)
  have ov : v o ≤ b := by
    apply (mul_le_mul_iff_left₀ (vp lo)).mp
    exact (mul_le_mul_of_nonneg_left al (vp o).le).trans (avBound lo).2
  have avp (i) : 0≤av i := sum_nonneg (fun j _ ↦ mul_nonneg (nn i j).1 (vp j).le)
  have lower : v hi/b^2 ≤ av hi := by
    apply (div_le_iff₀ (sq_pos_of_pos bp)).mpr
    nlinarith only [(avBound hi).1,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ov
        bp.le) (avp hi)]
  have upper : av lo ≤ b^2*v lo := by
    nlinarith only [mul_le_mul_of_nonneg_left (avBound lo).2 bp.le,mul_le_mul_of_nonneg_right
        vo (avp lo)]
  let A := 1/b^2-1+d; let B := b^2-1+d
  have Ap : 0<A := by dsimp [A]; linarith only [room]
  have Bp : 0<B := by dsimp [B]; nlinarith only [dp,one,sq_nonneg (b-1)]
  have width : A*v hi ≤ B*v lo := by
    dsimp [A,B]
    rw [div_eq_mul_inv] at lower
    rw [one_div]
    nlinarith only [mn,mx,lower,upper]
  have ratio (i j) : v i ≤ (B/A)*v j := by
    apply (mul_le_mul_iff_right₀ Ap).mp; rw [←mul_assoc,mul_div_cancel₀ _ Ap.ne'];
    nlinarith only [width,mul_le_mul_of_nonneg_left (hi' i) Ap.le,mul_le_mul_of_nonneg_left
        (lo' j) Bp.le]
  have all (i j : I) : H i j ≤ c*K i j ∧ K i j ≤ c*H i j := by
    change H i j ≤ (b^2*(B/A))*K i j ∧ K i j ≤ (b^2*(B/A))*H i j
    constructor
    · apply (mul_le_mul_iff_left₀ (vp i)).mp
      nlinarith only [(edge i j).1,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ov
          bp.le) (mul_nonneg (nn i j).1 (vp j).le),mul_le_mul_of_nonneg_left (ratio j i)
          (mul_nonneg (sq_nonneg b) (nn i j).1)]
    · apply (mul_le_mul_iff_left₀ (vp j)).mp
      nlinarith only [mul_le_mul_of_nonneg_left (edge i j).2 bp.le,mul_le_mul_of_nonneg_right
          vo (mul_nonneg (nn i j).1 (vp j).le),mul_le_mul_of_nonneg_left (ratio i j)
          (mul_nonneg (sq_nonneg b) (nn i j).2)]
  obtain ⟨u,v,zero⟩ := missing
  have hz := (all u v).1; rw [zero,mul_zero] at hz
  exact ⟨all,u,v,zero,le_antisymm hz (nn u v).2⟩

end MathlibExt.Probability.AnchoredTriangleNoise
