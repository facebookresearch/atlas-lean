/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **A reused randomized bit has a strict evidence ceiling even for heterogeneous reports.**
A secret bit first passes through a symmetric channel with correct-to-error odds $k>1$.
Each of finitely many releases independently reports that same stored bit, with odds $u_i>1$.
Multiply $u_i$ for every one and $1/u_i$ for every zero to obtain transcript odds $t$ for
one stored bit against zero. The likelihood ratio for the original secret is $(kt+1)/(t+k)$.
Only the all-one transcript attains its maximum, which falls short of $k$ by
$(k^2-1)/(k+\prod_i u_i)$. For any desired evidence $1\le e<k$, the exact required product
of signed report odds is $(ke-1)/(k-e)$. Coarsening reports cannot beat the transcript bound.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.21, pp. 669–670, asks about orderings of binary symmetric
experiments. Proved here: the finite transcript ceiling and evidence test for a reused bit.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem memoized_bit_transcript_ceiling {ι : Type*} [Fintype ι] (k : ℝ) (hk : 1 < k)
    (u : ι → ℝ) (hu : ∀ i, 1 < u i) :
    let T := fun (b : ι → Bool) => ∏ i,if b i then u i else 1/u i
    let H := fun t : ℝ => (k*t+1)/(t+k); let U := ∏ i,u i
    let P := fun a c : ℝ => (k*a+c)/(k+1); let Q := fun a c : ℝ => (a+k*c)/(k+1)
    (∀ a>0,∀ c>0,P a c/Q a c=H (a/c)) ∧
      k-H U=(k^2-1)/(k+U) ∧ H U<k ∧
      (∀ b,H (T b)≤H U ∧ (H (T b)=H U ↔ ∀ i,b i=true) ∧
        ∀ e∈Set.Ico (1:ℝ) k,e≤H (T b) ↔ (k*e-1)/(k-e)≤T b) ∧
      ∀ {η : Type} [Fintype η] (w z : η → ℝ) (b : η → ι → Bool),
        (∀ j,0≤w j) → (∀ j,0<z j) → 0<(∑ j,w j*Q (z j*T (b j)) (z j)) →
          (∑ j,w j*P (z j*T (b j)) (z j))/(∑ j,w j*Q (z j*T (b j)) (z j))≤H U := by
  classical
  intro T H U P Q
  have kp := zero_lt_one.trans hk; have pos i := zero_lt_one.trans (hu i)
  have up : 0<U := prod_pos (fun i _ => pos i)
  have mix a (ap : 0<a) c (cp : 0<c) : P a c/Q a c=H (a/c) := by
    dsimp only [P,Q,H]; field_simp
  have short : k-H U=(k^2-1)/(k+U) := by dsimp only [H]; rw [add_comm U k]; field_simp; ring
  have ks : 0<k+1 := by linarith only [kp]
  have prod : 0<k^2-1 := by nlinarith only [mul_pos (sub_pos.mpr hk) ks]
  have cap : H U<k := sub_pos.mp (short ▸ div_pos prod (add_pos kp up))
  have mono a c (ap : 0<a) (cp : 0<c) (ac : a<c) : H a<H c := by
    dsimp only [H]; rw [div_lt_div_iff₀ (add_pos ap kp) (add_pos cp kp)]
    nlinarith only [mul_pos (sub_pos.mpr ac) (mul_pos (sub_pos.mpr hk) ks)]
  have tp (b : ι → Bool) : 0<T b := prod_pos (fun i _ => by
    split_ifs <;> first | exact pos i | exact one_div_pos.mpr (pos i))
  have bound (b : ι → Bool) : T b≤U ∧ (T b=U ↔ ∀ i,b i=true) := by
    let f := fun i => if b i then u i else 1/u i
    have fp i : 0<f i := by
      dsimp only [f]
      split_ifs <;> first | exact pos i | exact one_div_pos.mpr (pos i)
    have il i : 1/u i<u i := (div_lt_iff₀ (pos i)).mpr
      (by nlinarith only [hu i,sq_pos_of_pos (sub_pos.mpr (hu i))])
    have le i : f i≤u i := by
      dsimp only [f]
      split_ifs <;> first | exact le_rfl | exact (il i).le
    have prodLE (s : Finset ι) : (∏ j∈s,f j)≤∏ j∈s,u j := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
          rw [prod_insert hj,prod_insert hj]; exact mul_le_mul (le j) ih
            (prod_pos (fun i _ => fp i)).le (pos j).le
    refine ⟨prodLE univ,⟨?_,?_⟩⟩
    · intro eq i; by_contra ne
      have lo : f i<u i := by dsimp only [f]; simp only [ne,ite_false]; exact il i
      have a := prod_pos (s:=univ.erase i) (fun j _ => fp j)
      have z := mul_lt_mul_of_pos_right lo a
      have zz := prodLE (univ.erase i)
      have ee : (∏ j,f j)<∏ j,u j := by
        rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ _ (mem_univ i)]
        exact z.trans_le (mul_le_mul_of_nonneg_left zz (pos i).le)
      exact ee.ne eq
    · intro h; dsimp only [T,U]; simp [h]
  have top b : H (T b)≤H U := by
    rcases (bound b).1.lt_or_eq with h|h
    · exact (mono _ _ (tp _) up h).le
    · rw [h]
  refine ⟨mix,short,cap,?_,?_⟩
  · intro b; refine ⟨top _,⟨?_,?_⟩,?_⟩
    · intro eq; apply (bound b).2.mp
      exact (bound b).1.eq_of_not_lt (fun h => (mono _ _ (tp b) up h).ne eq)
    · intro all; rw [(bound b).2.mpr all]
    · intro e he; dsimp only [H]
      rw [le_div_iff₀ (add_pos (tp b) kp),div_le_iff₀ (sub_pos.mpr he.2)]
      constructor <;> intro h <;> linarith only [h]
  · intro η _ w z b wn zp tot; apply (div_le_iff₀ tot).mpr; rw [mul_sum]; apply sum_le_sum
    intro j _
    have q : 0<Q (z j*T (b j)) (z j) :=
      div_pos (add_pos (mul_pos (zp j) (tp _)) (mul_pos kp (zp j))) (by positivity)
    have r := mix (z j*T (b j)) (mul_pos (zp j) (tp (b j))) (z j) (zp j)
    rw [mul_div_cancel_left₀ _ (zp j).ne'] at r
    have le := (div_le_iff₀ q).mp (r.trans_le (top _))
    nlinarith only [mul_le_mul_of_nonneg_left le (wn j)]

end InformationTheory
