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
# Origin-dependent restarts and their common-row ambiguity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walk evolution by transition matrices.
The origin-dependent restart model and its ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AnchoredRestartRowGauge
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Endpoint table with restarts selected by the original starting site.** At each
tick the current endpoint acts through the continuation table $T$, and the row of
$R$ belonging to the original site contributes anew. For a probabilistic model use
nonnegative tables with continuation row sum $t$ and restart row sum $1-t$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walk evolution by matrix products. The
origin-dependent repeated restart operation is defined here. -/
def endpoint (R T : Matrix I I ℝ) : ℕ → Matrix I I ℝ
  | 0 => 1
  | n+1 => R+endpoint R T n*T

/-- **Two horizons identify precisely a common-row transfer.** Assume the reference
continuation and restart rows have constant, complementary sums, and that every
column harmonic for the reference one-step table is constant. Against any second
pair of real tables, agreement at steps one and two is equivalent to transferring a
single destination-dependent vector from every restart row to every continuation row.
This ambiguity preserves all endpoint horizons. The argument allows signed tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan studies iterated walk transitions. The ambiguity
for origin-dependent restarts and its persistence at later horizons are proved here. -/
theorem fibers (R T S U : Matrix I I ℝ) (t : ℝ) (o : I)
    (rt : ∀ i, (∑ j, T i j) = t) (rr : ∀ i, (∑ j, R i j) = 1 - t)
    (harm : ∀ v : I → ℝ, (∀ i, (∑ j, (R + T) i j * v j) = v i) → ∀ i, v i = v o) :
    let short := endpoint R T 1=endpoint S U 1 ∧ endpoint R T 2=endpoint S U 2
    (short ↔ ∃ w : I → ℝ,∀ i j,U i j=T i j+w j ∧ S i j=R i j-w j) ∧
      (short ↔ ∀ n,endpoint R T n=endpoint S U n) := by
  intro short
  have one (A B : Matrix I I ℝ) : endpoint A B 1=A+B := by simp [endpoint]
  have rows n i : (∑ j,endpoint R T n i j)=1 := by
    induction n generalizing i with
    | zero => simp [endpoint,Matrix.one_apply]
    | succ n ih =>
      simp only [endpoint,Matrix.add_apply,Matrix.mul_apply,sum_add_distrib,rr]
      rw [sum_comm]; simp only [← mul_sum,rt,← sum_mul,ih]; ring
  have forward (h : short) : ∃ w : I → ℝ,∀ i j,U i j=T i j+w j ∧ S i j=R i j-w j := by
    obtain ⟨a,b⟩ := h; rw [one,one] at a
    change R+endpoint R T 1*T=S+endpoint S U 1*U at b; rw [one,one,← a] at b
    let D := U-T; have fixed : (R+T)*D=D := by
      dsimp [D]; rw [Matrix.mul_sub]; ext i j
      have x := congrFun (congrFun a i) j; have y := congrFun (congrFun b i) j
      simp only [Matrix.add_apply,Matrix.sub_apply] at *; linarith only [x,y]
    refine ⟨fun j ↦ D o j,?_⟩; intro i j
    have col := harm (fun k ↦ D k j)
      (fun k ↦ by simpa [Matrix.mul_apply] using congrFun (congrFun fixed k) j) i
    have first := congrFun (congrFun a i) j; change R i j+T i j=S i j+U i j at first
    change U i j-T i j=D o j at col; constructor <;> linarith
  have all (h : ∃ w : I → ℝ,∀ i j,U i j=T i j+w j ∧ S i j=R i j-w j) n :
      endpoint R T n=endpoint S U n := by
    obtain ⟨w,fit⟩ := h; induction n with
    | zero => rfl
    | succ n ih =>
      rw [endpoint,endpoint,← ih]; ext i j
      simp only [Matrix.add_apply,Matrix.mul_apply,(fit i j).2,fun k ↦ (fit k j).1,mul_add,
        sum_add_distrib,← sum_mul,rows,one_mul]; ring
  have cut (h : ∀ n,endpoint R T n=endpoint S U n) : short := ⟨h 1,h 2⟩
  exact ⟨⟨forward,fun w ↦ cut (all w)⟩,⟨fun h ↦ all (forward h),cut⟩⟩

end MathlibExt.Probability.AnchoredRestartRowGauge
