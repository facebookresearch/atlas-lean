/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen

namespace InformationTheory

open Finset Real

/-- **Optimality certificate for a finite mixture fit.** Fix a target law $p$ on a finite
alphabet and a nonempty finite collection of strictly positive component laws $K_j$. For
mixing weights $a$ let $q$ be their mixture and set $s_j=\sum_x p_x K_j(x)/q_x$. The posterior
reweighting $a'_j=a_j s_j$ is a probability law. The best KL divergence from $p$ to any such
mixture lies between $D(p\Vert q)-\log\max_j s_j$ and $D(p\Vert q)$ in nats. In particular
zero gap certifies global optimality, even when some mixing weights vanish.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §5.6, (5.31)–(5.32), pp. 103–104, for the mixture objective, update and gap
bound. The finite certificate here allows zero mixing weights and does not assert convergence.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mixture_likelihood_gap {X J : Type*} [Fintype X] [Fintype J] [Nonempty J]
    (p : X → ℝ) (K : J → X → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1)
    (hk : ∀ j x, 0 < K j x) (kn : ∀ j, ∑ x, K j x = 1) (a : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (an : ∑ j, a j = 1) :
    let mix := fun (b : J → ℝ) x => ∑ j, b j*K j x
    let s := fun j => ∑ x, p x*(K j x/mix a x)
    let M := univ.sup' univ_nonempty s
    let D := fun b => ∑ x, p x*log (p x/mix b x)
    let L := sInf {d : ℝ | ∃ b : J → ℝ, (∀ j, 0 ≤ b j) ∧ ∑ j, b j = 1 ∧ d = D b}
    (∑ x, mix a x = 1) ∧ (∀ j, 0 ≤ a j*s j) ∧ (∑ j, a j*s j = 1) ∧
      1 ≤ M ∧ D a-log M ≤ L ∧ L ≤ D a := by
  classical
  intro mix s M D L
  have pos b (hb : ∀ j, 0 ≤ b j) (bn : ∑ j, b j = 1) x : 0 < mix b x := by
    have ex : ∃ j, 0 < b j := by
      by_contra! h; have := sum_nonpos (s := univ) fun j _ => h j; linarith
    obtain ⟨j,hj⟩ := ex; exact sum_pos' (fun i _ => mul_nonneg (hb _) (hk _ _).le)
      ⟨j,mem_univ _,mul_pos hj (hk _ _)⟩
  have ps := pos a ha an
  have s0 j : 0 ≤ s j := sum_nonneg fun x _ => mul_nonneg (hp x) (div_pos (hk _ _) (ps _)).le
  have exchange (b : J → ℝ) : ∑ x, p x*(mix b x/mix a x) = ∑ j, b j*s j := by
    dsimp only [mix,s]; simp_rw [sum_div,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro x _; ring
  have ast : ∑ j, a j*s j = 1 := by rw [← exchange]; simp [(ps _).ne',pn]
  have avg (b : J → ℝ) (hb : ∀ j, 0 ≤ b j) (bn : ∑ j, b j=1) : ∑ j, b j*s j ≤ M :=
    (sum_le_sum (s := univ) fun j hj => mul_le_mul_of_nonneg_left (le_sup' s hj) (hb j)).trans_eq
      (by rw [← sum_mul,bn,one_mul])
  have one : 1 ≤ M := ast ▸ avg a ha an
  have bound (b : J → ℝ) (hb : ∀ j, 0 ≤ b j) (bn : ∑ j, b j=1) : D a-log M ≤ D b := by
    have pb := pos b hb bn
    have posM := zero_lt_one.trans_le one
    have row x : p x*log (p x/mix a x)-p x*log (p x/mix b x) = p x*log (mix b x/mix a x) := by
      by_cases z : p x=0
      · simp [z]
      · rw [log_div z (ps x).ne',log_div z (pb x).ne',log_div (pb x).ne' (ps x).ne']; ring
    have j := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ) (w := p)
      (p := fun x => mix b x/mix a x) (fun x _ => hp x) pn (fun x _ => div_pos (pb x) (ps x))
    simp only [smul_eq_mul] at j
    have total : 0 < ∑ x, p x*(mix b x/mix a x) := by
      have ex : ∃ x, 0<p x := by
        by_contra! h; have := sum_nonpos (s := univ) fun x _ => h x; linarith
      obtain ⟨x,hx⟩ := ex; exact sum_pos' (fun i _ => mul_nonneg (hp _) (div_pos (pb _) (ps _)).le)
        ⟨x,mem_univ _,mul_pos hx (div_pos (pb _) (ps _))⟩
    have e : D a-D b = ∑ x, p x*log (mix b x/mix a x) := by
      dsimp [D]; rw [← sum_sub_distrib]; simp_rw [row]
    have H := j.trans (log_le_log total ((exchange b).le.trans (avg b hb bn))); linarith
  have feasible : D a ∈ {d : ℝ | ∃ b : J → ℝ, (∀ j, 0 ≤ b j) ∧ ∑ j, b j = 1 ∧ d = D b} :=
    ⟨a,ha,an,rfl⟩
  have lower : ∀ d ∈ {d : ℝ | ∃ b : J → ℝ, (∀ j, 0 ≤ b j) ∧ ∑ j, b j = 1 ∧ d = D b},
      D a-log M ≤ d := by
    rintro _ ⟨b,hb,bn,rfl⟩; exact bound b hb bn
  refine ⟨?_,fun j => mul_nonneg (ha _) (s0 _),ast,one,
    le_csInf ⟨_,feasible⟩ lower,csInf_le ⟨_,lower⟩ feasible⟩
  dsimp only [mix]; rw [sum_comm]; simp_rw [← mul_sum,kn,mul_one]; exact an

end InformationTheory
