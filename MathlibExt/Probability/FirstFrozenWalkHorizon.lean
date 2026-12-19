/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Earliest detectable frozen-environment horizon

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37; §4.3.2, walk powers, pp. 105–106. Vadhan composes walk
transitions. The hidden binary environment and its first distinguishable horizon are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FirstFrozenWalkHorizon
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Twice the discrepancy due to freezing a binary transition environment.** The
two equiprobable transitions are $A+D$ and $A-D$. Fixing one for all steps averages their
powers, whereas a fresh independent choice at each step gives a power of their mean.
The expression also makes sense for arbitrary square real matrices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37; §4.3.2, walk powers, pp. 105–106. Vadhan uses powers for
repeated walk transitions. The comparison to resampling the environment at every step is defined
here. -/
def excess (A D : Matrix I I ℝ) (n : ℕ) := (A+D)^n+(A-D)^n-(A^n+A^n)

/-- **The first nonzero sandwich gives the first nonzero frozen-walk discrepancy.**
For two square real matrices on a finite state space, agreement through $k+1$ steps is
equivalent to vanishing of every $D A^j D$ for $j<k$. Under this condition the doubled
discrepancy at $k+2$ is twice $D A^k D$. The result applies to stochastic environments
without detailed balance, and includes the empty initial test at $k=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37; §4.3.2, walk powers, pp. 105–106. Vadhan composes
transition matrices. The ordered sandwich criterion for agreement across horizons is proved here.
-/
theorem onset (A D : Matrix I I ℝ) (k : ℕ) :
    let S := fun j : ℕ ↦ D*A^j*D
    ((∀ n ≤ k+1,excess A D n=0) ↔ ∀ j < k,S j=0) ∧
      ((∀ j < k,S j=0) → excess A D (k+2)=S k+S k) := by
  intro S
  have recur n : excess A D (n+1)=excess A D n*A+((A+D)^n*D-(A-D)^n*D) := by
    dsimp [excess]; rw [pow_succ,pow_succ,pow_succ]; noncomm_ring
  have tails n (h : ∀ j<n,S j=0) : (A+D)^n*D=A^n*D ∧ (A-D)^n*D=A^n*D := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨l,r⟩ := ih (fun j hj ↦ h j (by omega)); have z := h n (by omega)
      change D*A^n*D=0 at z
      rw [pow_succ',pow_succ',pow_succ']; simp only [Matrix.mul_assoc] at *
      rw [l,r,add_mul,sub_mul,z,add_zero,sub_zero]; exact ⟨rfl,rfl⟩
  have through n (h : ∀ j<n,S j=0) : ∀ t ≤ n+1,excess A D t=0 := by
    intro t le; induction t with
    | zero => simp [excess]
    | succ t ih =>
      obtain ⟨a,b⟩ := tails t (fun j hj ↦ h j (by omega))
      rw [recur,ih (by omega),a,b]; simp
  have next n (h : ∀ j<n,S j=0) : excess A D (n+2)=S n+S n := by
    obtain ⟨a,b⟩ := tails n h; rw [recur,through n h (n+1) (by omega),zero_mul,zero_add]
    rw [pow_succ',pow_succ',Matrix.mul_assoc,Matrix.mul_assoc,a,b]; dsimp only [S]; noncomm_ring
  refine ⟨⟨?_,through k⟩,next k⟩; intro h j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro le; have eq := next j (fun t ht ↦ ih t ht (by omega)); rw [h _ (by omega)] at eq
    ext i l; have e := congrFun (congrFun eq i) l; change 0=S j i l+S j i l at e
    change S j i l=0; linarith only [e]

end MathlibExt.Probability.FirstFrozenWalkHorizon
