/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Closed form and minimizing orders of $k+1+\sum_{j\ge1}q^{2^kj}$.**
Fix $0<q<1$, put $z_k=q^{2^k}$, and let $s(k)=k+1+\sum_{j\ge1}q^{2^kj}$. Then
$s(k)=k+1+z_k/(1-z_k)$ and $s(k+1)-s(k)=(1-z_k-z_k^2)/(1-z_k^2)$. An order $k$ minimizes $s$
over all natural numbers exactly when $z_k+z_k^2\le1$ and, for $k\ge1$,
$z_{k-1}+z_{k-1}^2\ge1$; ties are allowed at either boundary. Read as a code length, for a
source with $\Pr[X\ge j]=q^j$ the value $s(k)$ is the expected length of the order-$k$ Rice
code; the theorem proves the statements about $s$, not this reading.

Source: A. Kiely, *Selecting the Golomb Parameter in Rice Coding*, IPN Progress Report 42-159
(15 November 2004), §III.A, Eq. (7) and the condition that follows it, with the convexity
remark in §II.A, derives this closed form for the expected Rice code length of a geometric
source and the adjacent-order criterion for its optimal order. -/
public theorem geometric_rice_order (q : ℝ) (hp : 0 < q) (hq : q < 1) :
    let z := fun k : ℕ => q^(2^k)
    let score := fun k : ℕ => (k:ℝ)+1+(∑' j : ℕ, q^((2^k)*(j+1)))
    (∀ k : ℕ, score k = k+1+z k/(1-z k)) ∧
      (∀ k, score (k+1)-score k = (1-z k-(z k)^2)/(1-(z k)^2)) ∧ ∀ k,
      (∀ j, score k ≤ score j) ↔ z k+(z k)^2 ≤ 1 ∧
        (∀ j, j+1=k → 1 ≤ z j+(z j)^2) := by
  intro z score
  have zp (k : ℕ) : 0 < z k := pow_pos hp _
  have zl (k : ℕ) : z k < 1 := pow_lt_one₀ hp.le hq (by positivity)
  have sqr k : z (k+1)=(z k)^2 := by dsimp only [z]; rw [pow_succ (2:ℕ),pow_mul]
  have mon : Antitone z := antitone_nat_of_succ_le fun k => by
    rw [sqr]; nlinarith only [mul_nonneg (zp k).le (sub_nonneg.mpr (zl k).le)]
  let f := fun k => z k+(z k)^2
  have fm : Antitone f := fun _ _ h => add_le_add (mon h) (pow_le_pow_left₀ (zp _).le (mon h) 2)
  have val k : score k = k+1+z k/(1-z k) := by
    dsimp only [score]; congr 1
    have term j : q^(2^k*(j+1)) = (z k)^j * z k := by rw [pow_mul,pow_succ]
    simp_rw [term]; rw [tsum_mul_right,tsum_geometric_of_lt_one (zp k).le (zl k)]; ring
  have change' k : score (k+1)-score k = (1-z k-(z k)^2)/(1-(z k)^2) := by
    have h : 0 < 1-(z k)^2 := sub_pos.mpr (pow_lt_one₀ (zp k).le (zl k) (by decide))
    rw [val,val,sqr]; push_cast; field_simp [h.ne',(sub_pos.mpr (zl k)).ne']; ring
  have inc k : score k ≤ score (k+1) ↔ f k ≤ 1 := by
    rw [←sub_nonneg,change']
    have den : 0 < 1-(z k)^2 := sub_pos.mpr (pow_lt_one₀ (zp k).le (zl k) (by decide))
    rw [le_div_iff₀ den,zero_mul]; dsimp only [f]; constructor <;> intro h <;> linarith
  have dec k : score (k+1) ≤ score k ↔ 1 ≤ f k := by
    rw [←sub_nonpos,change']
    have den : 0 < 1-(z k)^2 := sub_pos.mpr (pow_lt_one₀ (zp k).le (zl k) (by decide))
    rw [div_le_iff₀ den,zero_mul]; dsimp only [f]; constructor <;> intro h <;> linarith
  refine ⟨val,change',?_⟩; intro k; constructor
  · intro h; exact ⟨(inc k).mp (h _),fun j eq => (dec j).mp (eq ▸ h j)⟩
  · rintro ⟨hi,lo⟩ j; rcases le_total k j with h|h
    · induction j,h using Nat.le_induction with
      | base => rfl
      | succ i h ih => exact ih.trans ((inc i).mpr ((fm h).trans hi))
    · have down : ∀ i, j ≤ i → i ≤ k → score i ≤ score j := by
        intro i hji; induction i,hji using Nat.le_induction with
        | base => intro; rfl
        | succ i h ih => intro hlast; apply le_trans _ (ih (by omega))
                         apply (dec i).mpr; have pre := lo (k-1) (by omega)
                         exact pre.trans (fm (by omega))
      exact down k h le_rfl

end InformationTheory
