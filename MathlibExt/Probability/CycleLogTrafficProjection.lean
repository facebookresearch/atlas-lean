/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Log-ratio correction on a walk cycle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed and undirected walks, pp. 35–37. Vadhan describes finite random walks. The
weighted least-square correction of cycle log ratios is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CycleLogTrafficProjection
open Finset Real

/-- **Discrepancy of a closed log-potential fit.** On a cycle with $n$ indexed
edges let $a$ be the observed forward-minus-backward log rates. A potential $u$ on the
unrolled cycle is closed when $u(n)=u(0)$. Charge the squared mismatch at each edge
according to its positive weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed and undirected walks, pp. 35–37. Vadhan treats directed and undirected walks.
This score fits cycle log ratios rather than the transition matrix itself. -/
noncomputable def energy (n : ℕ) (a w u : ℕ → ℝ) :=
  ∑ i ∈ range n,w i*(a i-(u (i+1)-u i))^2

/-- **Cycle imbalance and its weighted least-square correction.** For a nonempty
cycle with positive forward and backward rates and positive fitting weights, write $s$
for the sum of log ratios and $d$ for the sum of reciprocal weights. The minimum over
closed potentials is $s^2/d$. Every minimizing potential leaves residual $s/(dw_i)$ at
edge $i$. The excess energy is the weighted squared distance between edge increments.
A strictly positive closed detailed-balance mass exists exactly when $s=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed and undirected walks, pp. 35–37. Vadhan describes walk evolution on directed and
undirected graphs. The fit of the log-rate ratios and the detailed-balance criterion on a
weighted cycle are proved here. -/
theorem fit (n : ℕ) (hn : 0 < n) (f b w : ℕ → ℝ) (hf : ∀ i, 0 < f i) (hb : ∀ i, 0 < b i)
    (hw : ∀ i, 0 < w i) :
    let a := fun i ↦ log (f i)-log (b i); let s := ∑ i ∈ range n,a i
    let d := ∑ i ∈ range n,(w i)⁻¹
    ∃ u : ℕ → ℝ,u n=u 0 ∧ (∀ i<n,u (i+1)-u i=a i-s/d/w i) ∧
      (∀ v : ℕ → ℝ,v n=v 0 → energy n a w v=s^2/d+
        ∑ i ∈ range n,w i*((v (i+1)-v i)-(u (i+1)-u i))^2) ∧
      ((∃ m : ℕ → ℝ,(∀ i,0<m i) ∧ m n=m 0 ∧ ∀ i<n,m i*f i=m (i+1)*b i) ↔ s=0) := by
  intro a s d
  have pos : 0<d := sum_pos (fun i _ ↦ inv_pos.mpr (hw i)) (nonempty_range_iff.mpr hn.ne')
  let u := fun j ↦ ∑ i ∈ range j,(a i-s/d/w i)
  have inc i : u (i+1)-u i=a i-s/d/w i := by simp only [u,sum_range_succ]; ring
  have closed : u n=u 0 := by
    dsimp [u]; simp_rw [sum_sub_distrib,div_eq_mul_inv,← mul_sum]; change s-s*d⁻¹*d=0
    field_simp [pos.ne']; ring
  refine ⟨u,closed,fun i _ ↦ inc i,?_,?_⟩
  · intro v wrap; let t := fun i ↦ (v (i+1)-v i)-(u (i+1)-u i)
    have tel (g : ℕ → ℝ) j : (∑ i ∈ range j,(g (i+1)-g i))=g j-g 0 := by
      induction j with | zero => simp | succ j ih => rw [sum_range_succ,ih]; ring
    have zero : (∑ i ∈ range n,t i)=0 := by
      dsimp [t]; rw [sum_sub_distrib,tel,tel,closed,wrap]; ring
    have cell i : w i*(a i-(v (i+1)-v i))^2=(s/d)^2*(w i)⁻¹-2*(s/d)*t i+w i*(t i)^2 := by
      dsimp [t]; rw [inc]; field_simp [(hw i).ne']; ring
    dsimp only [energy]
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,← mul_sum,zero,mul_zero,sub_zero]
    change (s/d)^2*d+_=s^2/d+_; congr 1; field_simp [pos.ne']
  · constructor
    · rintro ⟨m,mp,cl,det⟩; have edge i (hi : i<n) : a i=log (m (i+1))-log (m i) := by
        have l := congrArg log (det i hi)
        rw [log_mul (mp _).ne' (hf _).ne',log_mul (mp _).ne' (hb _).ne'] at l; dsimp [a]; linarith
      have recu k (hk : k≤n) : (∑ i ∈ range k,a i)=log (m k)-log (m 0) := by
        induction k with
        | zero => simp
        | succ k ih => rw [sum_range_succ,ih (by omega),edge k (by omega)]; ring
      dsimp [s]; rw [recu n le_rfl,cl,sub_self]
    · intro z; refine ⟨fun i ↦ exp (u i),fun i ↦ exp_pos _,congrArg exp closed,?_⟩; intro i _
      have h := inc i; rw [z] at h; simp only [zero_div,sub_zero] at h
      have eq : u i+log (f i)=u (i+1)+log (b i) := by dsimp [a] at h; linarith
      simpa only [exp_add,exp_log (hf i),exp_log (hb i)] using congrArg exp eq

end MathlibExt.Probability.CycleLogTrafficProjection
