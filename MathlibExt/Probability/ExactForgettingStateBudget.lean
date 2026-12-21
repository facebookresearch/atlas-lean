/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# State budget for exact finite-time forgetting

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7,
Nos. 1–3 (2011), 1–336, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan gives a contraction
estimate for powers of a regular walk. The exact first horizon and its realization by positive
transition probabilities are established here.
-/

@[expose] public section

namespace MathlibExt.Probability.ExactForgettingStateBudget

/-- **Readout after a fixed number of steps.**
On a finite state space, a score $f$ pays $f(i)$ at state $i$. Starting from $i$,
the zero-step reading is $f(i)$ and the next reading averages the remaining-horizon
readings with the transition row. Nonnegative unit rows give conditional expectations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies
powers of a regular walk. The readout here is defined for arbitrary real rows. -/
def readAt {X : Type*} [Fintype X] (P : X → X → ℝ) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | t+1 => fun i ↦ ∑ j, P i j * readAt P f t j

/-- **A readout which ever forgets its start does so by one less than the state count.**
Take $d+1$ states and a real transition array with all row sums one. For any real score,
if its reading is constant across starts at some finite horizon, it is already constant
across starts at horizon $d$. This remains true without any sign constraint on the rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan bounds
decay toward uniformity for a regular walk. The exact finite forgetting bound is proved here. -/
theorem latest (d : ℕ) (P : Fin (d + 1) → Fin (d + 1) → ℝ) (row : ∀ i, ∑ j, P i j = 1)
    (f : Fin (d + 1) → ℝ) (m : ℕ) (flat : ∀ i j, readAt P f m i = readAt P f m j) :
    ∀ i j, readAt P f d i = readAt P f d j := by
  let z := Fin.last d
  let D := fun (v : Fin (d+1) → ℝ) (i : Fin d) ↦ v i.castSucc - v z
  let M : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ P i.castSucc j.castSucc - P z j.castSucc
  let A : Module.End ℝ (Fin d → ℝ) := M.mulVecLin
  have centered (i : Fin (d+1)) (v : Fin (d+1) → ℝ) :
      (∑ j, P i j*v j) = v z + ∑ j : Fin d, P i j.castSucc * D v j := by
    have r := row i; rw [Fin.sum_univ_castSucc] at r ⊢
    simp only [D,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    dsimp [z]; linear_combination (v (Fin.last d)) * r
  have rep (t : ℕ) : D (readAt P f t) = (A^t) (D f) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ',mul_apply_eq_comp,← ih]; funext i
      change (∑ j,P i.castSucc j*readAt P f t j) - (∑ j,P z j*readAt P f t j) =
        ∑ j : Fin d, (P i.castSucc j.castSucc - P z j.castSucc)*D (readAt P f t) j
      rw [centered,centered]; simp only [sub_mul,Finset.sum_sub_distrib]; ring
  have vanish : D f ∈ LinearMap.ker (A^m) := by
    rw [LinearMap.mem_ker,← rep]; funext i; exact sub_eq_zero.mpr (flat _ _)
  have atD := LinearMap.mem_ker.mp ((Module.End.ker_pow_le_ker_pow_finrank A m) vanish)
  simp only [Module.finrank_pi,Fintype.card_fin] at atD
  have eq := (rep d).trans atD
  have last (i : Fin (d+1)) : readAt P f d i = readAt P f d z := by
    refine Fin.lastCases rfl (fun j ↦ ?_) i; exact sub_eq_zero.mp (congrFun eq j)
  intro i j; exact (last i).trans (last j).symm

/-- **Strictly positive transitions attain every exact forgetting horizon.**
For each $d$ there is a strictly positive doubly stochastic kernel on $d+1$ states.
Every real score has the same expectation from every start at step $d$. At each earlier
step the two extreme starting states still give different probabilities of seeing the
last state. Thus a single marked-state readout certifies the delay. The bound is of interest
from $d=2$ on.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan bounds
contraction under transition powers. The attaining finite-horizon construction is proved here. -/
theorem attain (d : ℕ) : ∃ P : Fin (d+1) → Fin (d+1) → ℝ,
    (∀ i j,0 < P i j) ∧ (∀ i, ∑ j,P i j = 1) ∧ (∀ j, ∑ i,P i j = 1) ∧
    (∀ f i j,readAt P f d i = readAt P f d j) ∧ ∀ t < d,
      let bit := fun i : Fin (d+1) ↦ if i = Fin.last d then (1:ℝ) else 0
      readAt P bit t 0 ≠ readAt P bit t (Fin.last d) := by
  let N : ℝ := (d:ℝ)+1
  have pos : 0 < N := by dsimp [N]; positivity
  let e := 1/(2*N)
  have pe : 0 < e := by dsimp [e]; positivity
  have norm : e*N = 1/2 := by dsimp [e]; field_simp [pos.ne']
  let go (i : Fin (d+1)) (t : ℕ) : Fin (d+1) := ⟨min (i.val+t) d,by omega⟩
  let s := fun i ↦ go i 1
  let hit := fun (i j : Fin (d+1)) ↦ if s i = j then (1:ℝ) else 0
  let cnt := fun j ↦ ∑ i,hit i j
  let b := fun j ↦ (1-e*cnt j)/N
  let P := fun i j ↦ b j + e*hit i j
  have ones : (∑ _ : Fin (d+1),(1:ℝ)) = N := by simp [N]
  have hits (i) : ∑ j,hit i j = 1 := by simp [hit]
  have total : ∑ j,cnt j = N := by dsimp [cnt]; rw [Finset.sum_comm]; simpa only [hits] using ones
  have lim (j) : cnt j ≤ N := by
    rw [← ones]; apply Finset.sum_le_sum; intro i _; dsimp [hit]; split <;> norm_num
  have base : ∑ j,b j = 1-e := by
    dsimp [b]; rw [← Finset.sum_div,Finset.sum_sub_distrib,ones,← Finset.mul_sum,total]
    field_simp [pos.ne']
  have read (v : Fin (d+1) → ℝ) (i) : (∑ j,P i j*v j) = (∑ j,b j*v j)+e*v (s i) := by
    dsimp only [P]; simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    congr 1; simp [hit,ite_mul]
  have lift (f : Fin (d+1) → ℝ) (t : ℕ) (i j : Fin (d+1)) :
      readAt P f t i - readAt P f t j = e^t*(f (go i t)-f (go j t)) := by
    induction t generalizing i j with
    | zero =>
      have id0 (u : Fin (d+1)) : go u 0 = u := Fin.ext (by dsimp [go]; omega)
      simp [readAt,id0]
    | succ t ih =>
      have nxt (u : Fin (d+1)) : go (s u) t = go u (t+1) := Fin.ext (by dsimp [go,s]; omega)
      simp only [readAt,read]; have h := ih (s i) (s j); rw [nxt,nxt] at h
      rw [pow_succ]; linear_combination e*h
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro i j
    have bp : 0 < b j := div_pos (by nlinarith [mul_le_mul_of_nonneg_left (lim j) pe.le]) pos
    have nn : 0 ≤ hit i j := by dsimp [hit]; split <;> norm_num
    exact add_pos_of_pos_of_nonneg bp (mul_nonneg pe.le nn)
  · intro i; dsimp only [P]; rw [Finset.sum_add_distrib,base,← Finset.mul_sum,hits]; ring
  · intro j; dsimp only [P]; rw [Finset.sum_add_distrib,← Finset.mul_sum]
    change (∑ _ : Fin (d+1),b j) + e*cnt j = 1
    simp [b,N,Finset.sum_const]; field_simp [pos.ne']; ring
  · intro f i j; have fin (x : Fin (d+1)) : go x d = Fin.last d := Fin.ext (by dsimp [go]; omega)
    have q := lift f d i j; rw [fin,fin,sub_self,mul_zero] at q; exact sub_eq_zero.mp q
  · intro t ht; dsimp only
    let bit := fun i : Fin (d+1) ↦ if i = Fin.last d then (1:ℝ) else 0
    have ne : go 0 t ≠ Fin.last d := by
      intro h; have := congrArg Fin.val h; dsimp [go] at this; omega
    have yes : go (Fin.last d) t = Fin.last d := Fin.ext (by dsimp [go]; omega)
    have q := lift bit t 0 (Fin.last d)
    have leftBit : bit (go 0 t) = 0 := by simp [bit,ne]
    have rightBit : bit (go (Fin.last d) t) = 1 := by simp [bit,yes]
    rw [leftBit,rightBit] at q
    change readAt P bit t 0 ≠ readAt P bit t (Fin.last d)
    intro h; rw [h,sub_self] at q
    have hp := pow_pos pe t
    linarith

end MathlibExt.Probability.ExactForgettingStateBudget
