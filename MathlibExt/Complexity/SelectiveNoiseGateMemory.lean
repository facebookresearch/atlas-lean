/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Finset Set
open scoped BigOperators

private theorem chainDifference (n : ℕ) (p q : ℝ[X]) (dp : p.natDegree ≤ n)
    (dq : q.natDegree ≤ n) (zero : p.eval 0 = q.eval 0) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (same : ∀ j < n, p.eval (t ^ (2 ^ (j + 1))) - p.eval (t ^ (2 ^ j)) =
      q.eval (t ^ (2 ^ (j + 1))) - q.eval (t ^ (2 ^ j))) : p = q := by
  let f := p-q
  have eq j (hj : j≤n) : f.eval (t^(2^j))=f.eval t := by
    induction j with
    | zero => simp
    | succ i ih =>
      have a := same i (by omega); have b := ih (by omega)
      dsimp only [f] at *; simp only [eval_sub] at *; linarith only [a,b]
  let nodes := fun i : Fin (n+1) => t^(2^i.val)
  have inj : Function.Injective nodes := by
    intro i j v; apply Fin.ext
    exact Nat.pow_right_injective (by decide : 2≤2) ((pow_right_inj₀ ht.1 ht.2.ne).mp v)
  have const := eq_of_natDegree_lt_card_of_eval_eq f (C (f.eval t)) inj (fun i => by
    rw [eval_C]; exact eq i.val (by omega)) (by
      rw [natDegree_C,Nat.max_zero,Fintype.card_fin]
      exact Nat.lt_succ_of_le ((natDegree_sub_le p q).trans (max_le dp dq)))
  have z := congrArg (eval (0:ℝ)) const; rw [eval_C] at z
  change (p-q).eval 0=f.eval t at z; rw [eval_sub,zero,sub_self] at z
  exact sub_eq_zero.mp (show f=0 by rw [const,←z,map_zero])

/-- **A third selective noise application resolves a gate memory hidden in two applications.**
A spectrum has nonnegative level capacities at degrees one through $N$ for positive $N$.
A nonzero portion of the spectrum is susceptible to an extra application of coordinate
noise. The extra step is active with an unknown stationary probability $0<s<1$; each retry
keeps the previous activation decision with probability $0\le r<1$, otherwise resampling it.
The first-application changes from baseline at the $N$ successive retentions starting at
$0<t<1$ and squaring each time identify the polynomial of susceptible energies multiplied
by $s$. If $b_i$ are those scaled energies, retaining two-application data at $t$ fixes the
conditional repeat probability $q=r+(1-r)s$, but permits exactly the active fractions
$0<s\le q$ with $b_i\le s E_i$ at every level of capacity $E_i$. The three-application
reading at that same interior retention fixes both $s,r$ and hence the true susceptible
energies. Baseline-subtracted changes are used; no normalization of total energy is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, gives attenuation by degree under coordinate noise.
The selective repeated gate and active-mass ambiguity are derived here. -/
theorem selective_noise_gate_memory (N : ℕ) (E b B : Fin N → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (pos : ∀ i, 0 ≤ b i) (live : ∃ i, 0 < b i) (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let P := fun (a : Fin N → ℝ) => ∑ i,C (a i)*X^(i.val+1)
    let read := fun a z => (P a).eval (z^2)-(P a).eval z
    let K := fun (j : ℕ) => ∑ i,b i*t^(i.val+1)*(t^(i.val+1)-1)^j
    let Q := fun s r : ℝ => s+(1-s)*r
    let pair := fun s r => 2*K 1+Q s r*K 2
    let triple := fun s r => 3*K 1+(2*Q s r+Q s (r^2))*K 2+(Q s r)^2*K 3
    let ok := fun s r : ℝ => s∈Set.Ioo (0:ℝ) 1 ∧ r∈Set.Ico (0:ℝ) 1 ∧ ∀ i,b i≤s*E i
    ((∀ j<N,read b (t^(2^j))=read B (t^(2^j))) ↔ b=B) ∧
      (∀ s : ℝ,(∃ r,ok s r ∧ pair s r=2*K 1+q*K 2) ↔ 0<s ∧ s≤q ∧ ∀ i,b i≤s*E i) ∧
        ∀ s r S R,ok s r → ok S R → pair s r=pair S R → triple s r=triple S R → s=S ∧ r=R := by
  classical
  intro P read K Q pair triple ok
  have degree (a : Fin N → ℝ) : (P a).natDegree≤N := natDegree_sum_le_of_forall_le _ _
    fun i _ => by compute_degree; omega
  have coeff (a : Fin N → ℝ) (i : Fin N) : (P a).coeff (i.val+1)=a i := by
    dsimp only [P]; simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
    rw [sum_eq_single i]
    · simp
    · intro j _ ji; rw [ite_eq_right (by intro h; exact ji (Fin.ext (by omega)))]
    · simp
  have power (i : Fin N) : t^(i.val+1)<1 := pow_lt_one₀ ht.1.le ht.2 (Nat.succ_ne_zero _)
  have kp : 0<K 2 := by
    obtain ⟨j,pj⟩ := live
    apply sum_pos' (fun i _ => by positivity [pos i,ht.1])
    exact ⟨j,mem_univ _,mul_pos (mul_pos pj (pow_pos ht.1 _))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (power j).ne))⟩
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro diffs
      have equals := chainDifference N (P b) (P B) (degree b) (degree B) (by
        simp [P,eval_finsetSum,eval_mul,eval_pow]) t ht
        (fun j hj => by simpa only [read,pow_succ (2:ℕ),pow_mul] using diffs j hj)
      exact funext fun i => (coeff b i).symm.trans
        ((congrArg (·.coeff (i.val+1)) equals).trans (coeff B i))
    · rintro rfl _ _; rfl
  · intro s; constructor
    · rintro ⟨r,⟨ps,pr,h⟩,eq⟩; dsimp only [pair] at eq
      have same := mul_right_cancel₀ kp.ne' (add_left_cancel eq)
      change s+(1-s)*r=q at same
      exact ⟨ps.1,by nlinarith only [same,mul_nonneg (sub_nonneg.mpr ps.2.le) pr.1],h⟩
    · rintro ⟨ps,sq,cap⟩; have s1 := sq.trans_lt hq.2; let r := (q-s)/(1-s)
      have eq : (1-s)*r=q-s := mul_div_cancel₀ _ (sub_pos.mpr s1).ne'
      refine ⟨r,⟨⟨ps,s1⟩,⟨div_nonneg (sub_nonneg.mpr sq) (sub_pos.mpr s1).le,
        (div_lt_one (sub_pos.mpr s1)).mpr (by linarith only [hq.2])⟩,cap⟩,?_⟩
      dsimp only [pair,Q]; rw [eq]; ring
  · intro s r S R h H eq same; dsimp only [pair] at eq
    have ee := mul_right_cancel₀ kp.ne' (add_left_cancel eq)
    dsimp only [triple] at same; rw [ee] at same
    have lag := add_left_cancel (mul_right_cancel₀ kp.ne' (add_left_cancel (add_right_cancel same)))
    have id x y : Q x y-Q x (y^2)=y*(1-Q x y) := by dsimp only [Q]; ring
    have positive : 0<1-Q S R := by
      dsimp only [Q]; nlinarith only [mul_pos (sub_pos.mpr H.1.2) (sub_pos.mpr H.2.1.2)]
    have zz := id s r; rw [ee,lag] at zz
    have mem := mul_right_cancel₀ positive.ne' (zz.symm.trans (id S R))
    refine ⟨?_,mem⟩; apply mul_right_cancel₀ (sub_pos.mpr H.2.1.2).ne'; rw [mem] at ee
    dsimp only [Q] at ee; linear_combination ee

end MathlibExt.Probability
