/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Local loss of walk path affinity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows and powers, pp. 35–36. Vadhan studies powers of finite graph
transition matrices. The two-kernel path affinity and its exact loss criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.WalkAffinityLocalLoss
open Finset
variable {I : Type*} [Fintype I]

/-- **Weighted trajectory ending in a payoff.** Multiply the weights on each edge
of a finite trajectory by its last-state payoff. Starting from a fixed vertex, unit
payoff gives the probability of the specified path when the rows are stochastic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows and powers, pp. 35–36. Vadhan uses finite walk transition
matrices. This expression allows a payoff at the endpoint. -/
noncomputable def path (P : I → I → ℝ) (f : I → ℝ) : (n : ℕ) → I → (Fin n → I) → ℝ
  | 0,i,_ => f i
  | n+1,i,x => P i (x 0)*path P f n (x 0) (fun j ↦ x j.succ)

/-- **Last vertex of a recorded path.** An empty path ends at its starting vertex;
a nonempty path ends at the last listed state.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows and powers, pp. 35–36. Vadhan uses finite trajectories. Here
zero-length paths are included. -/
def endpoint : (n : ℕ) → I → (Fin n → I) → I
  | 0,i,_ => i
  | n+1,_,x => endpoint n (x 0) (fun j ↦ x j.succ)

/-- **Affinity loss from one additional transition.** For two nonnegative stochastic
rows at each state of a finite walk, the affinity of length-$n$ path laws from a common
start is the sum of square roots of their paired path masses. It equals the $n$-fold
geometric-mean kernel applied to one. The decrease on extending by one step is the same
kernel applied $n$ times to the local half-sum of squared differences of row square roots.
This loss is zero exactly when every path with positive mass under both models ends at
a state where the two rows agree. It need not test rows inaccessible under a common path.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition rows and powers, pp. 35–36. Vadhan studies finite graph walks using
powers of the transition matrix. The two-kernel affinity loss and its equality criterion are
proved here. -/
theorem loss (P Q : I → I → ℝ) (pn : ∀ i j, 0 ≤ P i j) (qn : ∀ i j, 0 ≤ Q i j)
    (pr : ∀ i, (∑ j, P i j) = 1) (qr : ∀ i, (∑ j, Q i j) = 1) :
    let K := fun i j ↦ Real.sqrt (P i j)*Real.sqrt (Q i j)
    let step := fun (f : I → ℝ) i ↦ ∑ j,K i j*f j
    let gap := fun i ↦ (∑ j,(Real.sqrt (P i j)-Real.sqrt (Q i j))^2)/2
    let A := fun n i ↦ ∑ x : Fin n → I,Real.sqrt (path P 1 n i x)*Real.sqrt (path Q 1 n i x)
    (∀ n i,A n i=(step^[n] 1) i) ∧ ∀ n i,A n i-A (n+1) i=(step^[n] gap) i ∧
      (A n i=A (n+1) i ↔ ∀ x : Fin n → I,0<path P 1 n i x → 0<path Q 1 n i x →
        P (endpoint n i x)=Q (endpoint n i x)) := by
  classical
  intro K step gap A
  have loc i : gap i=1-∑ j,K i j := by
    have term j : (Real.sqrt (P i j)-Real.sqrt (Q i j))^2=P i j+Q i j-2*K i j := by
      dsimp [K]; nlinarith [Real.sq_sqrt (pn i j),Real.sq_sqrt (qn i j)]
    dsimp [gap]; simp_rw [term,sum_sub_distrib,sum_add_distrib,← mul_sum,pr,qr]; ring
  have pos i : 0≤gap i := div_nonneg (sum_nonneg fun j _ ↦ sq_nonneg _) (by norm_num)
  have vanish i : gap i=0 ↔ P i=Q i := by
    constructor
    · intro z; have zero : (∑ j,(Real.sqrt (P i j)-Real.sqrt (Q i j))^2)=0 := by
          dsimp [gap] at z; linarith
      funext j; have h := (sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sq_nonneg (Real.sqrt (P i j)-Real.sqrt (Q i j)))).mp zero j (mem_univ _)
      have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp h)
      nlinarith [Real.sq_sqrt (pn i j),Real.sq_sqrt (qn i j)]
    · intro eq; dsimp [gap]; simp [eq]
  have unfoldP (R : I → I → ℝ) f n i : (∑ x : Fin n → I,path R f n i x)=
      ((fun (a : I → ℝ) j ↦ ∑ b,R j b*a b)^[n] f) i := by
    induction n generalizing i with
    | zero => simp [path]
    | succ n ih => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ I)),Fintype.sum_prod_type]
                   simp only [Fin.consEquiv_apply,path,Fin.cons_zero,Fin.cons_succ,← mul_sum,ih]
                   rw [Function.iterate_succ_apply']
  have prod n i (x : Fin n → I) :
      Real.sqrt (path P 1 n i x)*Real.sqrt (path Q 1 n i x)=path K 1 n i x := by
    induction n generalizing i with
    | zero => simp [path]
    | succ n ih =>
      simp only [path,Real.sqrt_mul (pn ..),Real.sqrt_mul (qn ..)]; rw [← ih]; dsimp [K]; ring
  have aff n i : A n i=(step^[n] 1) i := by dsimp only [A]; simp_rw [prod]; exact unfoldP K 1 n i
  have diff n i : A n i-A (n+1) i=(step^[n] gap) i := by
    simp_rw [aff]; induction n generalizing i with
    | zero => simp [step,loc]
    | succ n ih => rw [Function.iterate_succ_apply' step n,Function.iterate_succ_apply' step (n+1),
                     Function.iterate_succ_apply' step n gap]
                   change (∑ j,K i j*_)-(∑ j,K i j*_)=∑ j,K i j*_; rw [← sum_sub_distrib]
                   apply sum_congr rfl; intro j _; rw [← mul_sub,ih]
  have factors n i (x : Fin n → I) : path K gap n i x=path K 1 n i x*gap (endpoint n i x) := by
    induction n generalizing i with
    | zero => simp [path,endpoint]
    | succ n ih => simp only [path,endpoint,ih]; ring
  have non (R : I → I → ℝ) (h : ∀ i j,0≤R i j) n i (x : Fin n → I) : 0≤path R 1 n i x := by
    induction n generalizing i with
    | zero => simp [path]
    | succ n ih => exact mul_nonneg (h ..) (ih ..)
  have kn i j : 0≤K i j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨aff,?_⟩; intro n i; refine ⟨diff n i,?_⟩
  rw [← sub_eq_zero,diff,← unfoldP K gap n i]; simp_rw [factors]
  rw [sum_eq_zero_iff_of_nonneg (fun x _ ↦ mul_nonneg (non K kn n i x) (pos _))]
  constructor
  · intro all x hp hq; have eq := all x (mem_univ x); rw [← prod] at eq
    exact (vanish _).mp ((mul_eq_zero.mp eq).resolve_left
      (mul_pos (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hq)).ne')
  · intro all x _; by_cases z : path K 1 n i x=0; · rw [z,zero_mul]
    have plus := lt_of_le_of_ne (non K kn n i x) (Ne.symm z); rw [← prod] at plus
    have l := Real.sqrt_pos.mp (pos_of_mul_pos_left plus (Real.sqrt_nonneg _))
    have r := Real.sqrt_pos.mp (pos_of_mul_pos_right plus (Real.sqrt_nonneg _))
    rw [(vanish _).mpr (all x l r),mul_zero]

end MathlibExt.Probability.WalkAffinityLocalLoss
