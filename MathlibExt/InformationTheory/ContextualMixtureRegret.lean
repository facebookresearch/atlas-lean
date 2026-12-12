/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Bayesian contextual prediction factorizes the expert mixture causally.**
Take a finite nonempty family of conditional laws for labels in a finite alphabet, indexed
by contexts. Start with a positive prior on experts. On a fixed stream of contexts and labels,
after $t$ observations reweight each expert by its prior times its likelihood on that prefix.
The weighted next-label prediction is normalized for every next context. The product of these
predictions through time $n$ equals the prior mixture of the experts' whole-stream likelihoods.
Against each expert, the cumulative excess log loss is the log ratio of its posterior to
prior weight, at most the negative log prior weight in nats. All expert rows are positive.
No distribution of contexts is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.20(b–d), p. 271, asks for causal factorization of the
conditional product mixture under a capacity-achieving prior in supervised log-loss prediction.
The finite pathwise factorization for an arbitrary positive prior, posterior update and exact
regret identity in nats are proved here; no minimax theorem is claimed.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem contextual_mixture_regret {J X Y : Type*} [Fintype J] [Nonempty J] [Fintype Y]
    (w : J → ℝ) (K : J → X → Y → ℝ) (wp : ∀ j, 0 < w j) (wn : ∑ j, w j = 1)
    (kp : ∀ j x y, 0 < K j x y) (kn : ∀ j x, ∑ y, K j x y = 1) (x : ℕ → X) (y : ℕ → Y) :
    let L := fun j n => ∏ t ∈ range n, K j (x t) (y t)
    let Z := fun n => ∑ j, w j * L j n
    let post := fun n j => w j * L j n / Z n
    let pred := fun n u v => ∑ j, post n j * K j u v
    (∀ n, (∑ j, post n j) = 1 ∧ (∀ u, ∑ v, pred n u v = 1) ∧
      ∀ j, post (n + 1) j = post n j * K j (x n) (y n) / pred n (x n) (y n)) ∧
      ∀ n, (∏ t ∈ range n, pred t (x t) (y t)) = Z n ∧
        ∀ j, (∑ t ∈ range n, log (K j (x t) (y t) / pred t (x t) (y t))) =
          log (post n j / w j) ∧ log (post n j / w j) ≤ -log (w j) := by
  intro L Z post pred
  have lp j n : 0<L j n := prod_pos fun i _ => kp _ _ _
  have zp n : 0<Z n := sum_pos (fun j _ => mul_pos (wp _) (lp _ _)) univ_nonempty
  have pp n j : 0<post n j := div_pos (mul_pos (wp _) (lp _ _)) (zp n)
  have st j n : L j (n+1)=L j n*K j (x n) (y n) := prod_range_succ _ _
  have ps n : (∑ j,post n j)=1 := by dsimp only [post]; rw [← sum_div]; exact div_self (zp _).ne'
  have step n : pred n (x n) (y n)=Z (n+1)/Z n := by
    dsimp only [pred,post]; rw [sum_div]; apply sum_congr rfl; intro j _
    dsimp only [Z]; rw [st]; ring
  have pro n : (∏ t ∈ range n,pred t (x t) (y t))=Z n := by
    induction n with
    | zero => simpa [Z,L] using wn.symm
    | succ n ih => rw [prod_range_succ,ih,step]; field_simp [(zp n).ne']
  refine ⟨fun n => ⟨ps n,?_,?_⟩,fun n => ⟨pro n,?_⟩⟩
  · intro u; dsimp only [pred]; rw [sum_comm]; simp_rw [← mul_sum,kn,mul_one,ps]
  · intro j; rw [step]; dsimp only [post]; rw [st]; field_simp [(zp n).ne',(zp (n+1)).ne']
  · intro j
    have pr t : 0<pred t (x t) (y t) := by rw [step]; exact div_pos (zp _) (zp _)
    have ratio : post n j/w j=L j n/Z n := by dsimp only [post]; field_simp [(wp j).ne']
    refine ⟨?_,?_⟩
    · rw [← log_prod (fun t _ => (div_pos (kp _ _ _) (pr t)).ne'),prod_div_distrib,pro,ratio]
    · rw [log_div (pp n j).ne' (wp j).ne']; have le := (single_le_sum (fun i _ => (pp n i).le)
        (mem_univ j)).trans_eq (ps n)
      linarith [log_nonpos (pp n j).le le]

end InformationTheory
