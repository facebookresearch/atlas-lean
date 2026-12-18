/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

/-- **The reverse KL center is a logarithmic pool of channel rows.**
For finitely many strictly positive laws $p_i$ on a nonempty finite alphabet, let $w$ be a
law on their indices. Set $s_y=\exp(\sum_i w_i\log p_i(y))$ and $Z=\sum_y s_y$. Then
$0<Z\le1$. Over all output laws $q$, the minimum of $\sum_i w_i D(q\Vert p_i)$ is
$-\log Z$, attained only at $q_y=s_y/Z$. At any other law the excess is exactly its KL
divergence to this optimizer. Logs are natural; competing laws may have zero entries.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.45(c), (I.14), p. 184. The exercise states the infimum
(I.14) and that it is attained at the normalized geometric pool $\exp(\mathbb{E}\log p)$. The
specialization to finitely many strictly positive rows, the exact excess identity in nats, the
bound $0<Z\le1$ and uniqueness of the minimizer are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reverse_kl_channel_center {I Y : Type*} [Fintype I] [Fintype Y] [Nonempty Y]
    (w : I → ℝ) (p : I → Y → ℝ) (w0 : ∀ i, 0 ≤ w i) (wn : ∑ i, w i = 1)
    (pp : ∀ i y, 0 < p i y) (pn : ∀ i, ∑ y, p i y = 1) :
    let l := fun y => ∑ i, w i * log (p i y)
    let Z := ∑ y, exp (l y)
    let c := fun y => exp (l y) / Z
    let D := fun (q r : Y → ℝ) => ∑ y, q y * log (q y / r y)
    let cost := fun q => ∑ i, w i * D q (p i)
    0 < Z ∧ Z ≤ 1 ∧ (∑ y, c y) = 1 ∧ ∀ q, (∀ y, 0 ≤ q y) → (∑ y, q y) = 1 →
      cost q = D q c - log Z ∧ -log Z ≤ cost q ∧ (cost q = -log Z ↔ q = c) := by
  intro l Z c D cost
  have zp : 0 < Z := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have cp y : 0 < c y := div_pos (exp_pos _) zp
  have cn : ∑ y, c y = 1 := by dsimp only [c]; rw [← sum_div]; exact div_self zp.ne'
  have gap (q r : Y → ℝ) (q0 : ∀ y, 0 ≤ q y) (rp : ∀ y, 0 < r y) :
      ∀ y, 0 ≤ q y * log (q y / r y) - q y + r y := by
    intro y; have h := mul_le_mul_of_nonneg_left
      (self_sub_one_le_mul_log (div_nonneg (q0 y) (rp y).le)) (rp y).le
    rw [mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ (rp y).ne'] at h; linarith
  have nn (q r : Y → ℝ) (q0 : ∀ y, 0 ≤ q y) (rp : ∀ y, 0 < r y)
      (qn : ∑ y, q y=1) (rn : ∑ y, r y=1) : 0 ≤ D q r := by
    have h := sum_nonneg (s := univ) fun y _ => gap q r q0 rp y
    rw [sum_add_distrib,sum_sub_distrib,qn,rn] at h; dsimp [D]; linarith
  have iden (q : Y → ℝ) (q0 : ∀ y, 0 ≤ q y) (qn : ∑ y, q y=1) : cost q = D q c - log Z := by
    have atom r (rp : 0<r) y : q y*log (q y/r) = q y*log (q y)-q y*log r := by
      rcases (q0 y).eq_or_lt with h|h
      · simp [← h]
      · rw [log_div h.ne' rp.ne',mul_sub]
    have e y : (∑ i, w i*(q y*log (q y/p i y))) = q y*log (q y/c y)-q y*log Z := by
      simp_rw [atom _ (pp _ _),mul_sub,sum_sub_distrib,← sum_mul,wn,one_mul]
      have sw i : w i*(q y*log (p i y))=q y*(w i*log (p i y)) := by ring
      simp_rw [sw,← mul_sum,atom _ (cp y)]; change _-q y*l y=_
      dsimp only [c]; rw [log_div (exp_pos _).ne' zp.ne',log_exp]; ring
    dsimp only [cost,D]
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [e,sum_sub_distrib,← sum_mul,qn,one_mul]
  have cz : cost c = -log Z := by rw [iden _ (fun y => (cp y).le) cn]; simp [D]
  have cz0 : 0 ≤ cost c :=
    sum_nonneg fun i _ => mul_nonneg (w0 _)
      (nn c _ (fun y => (cp y).le) (pp i) cn (pn i))
  refine ⟨zp,(log_nonpos_iff zp.le).mp (by linarith),cn,?_⟩
  intro q q0 qn; rw [iden q q0 qn]; refine ⟨rfl,by linarith [nn q c q0 cp qn cn],?_⟩
  constructor
  · intro h; have dz : D q c = 0 := by linarith
    have total : (∑ y, (q y*log (q y/c y)-q y+c y))=0 := by
      rw [sum_add_distrib,sum_sub_distrib,qn,cn]; change D q c-1+1=0; linarith
    funext y; by_contra ne
    have g := (sum_eq_zero_iff_of_nonneg (fun y _ => gap q c q0 cp y)).mp total y (mem_univ y)
    have st := mul_lt_mul_of_pos_left (self_sub_one_lt_mul_log (div_nonneg (q0 y) (cp y).le)
      (fun hh => ne ((div_eq_one_iff_eq (cp y).ne').mp hh))) (cp y)
    rw [mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ (cp y).ne'] at st; linarith
  · rintro rfl; simp [D]

end InformationTheory
