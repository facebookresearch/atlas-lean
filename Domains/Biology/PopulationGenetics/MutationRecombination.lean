/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.LaSalle
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Logic.Relation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.UniformSpace.HeineCantor
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.PicardIteration
import MathlibExt.Probability.FiniteMarkovChainConvergence

/-!
# Global convergence of mutation and recombination

`mutation_recombination_global_convergence` gives the product equilibrium, convergence of
simplex trajectories, and concentration of stationary empirical laws in the finite model.
The source is Pirogov, Rybko, Kalinina and Gelfand, *Recombination processes and non-linear
Markov chains* (Section 2).
-/

@[expose] public section

namespace WantedExt.Biology.MutationRecombinationWanted

open Convexity Filter Finset Topology
open Set (Icc Ici Ioi)
open scoped Interval NNReal
open scoped BigOperators Matrix

abbrev Genome (K : Type*) (n : ℕ) := Fin n → K

abbrev Similarity (K : Type*) (n : ℕ) :=
  (I : Finset (Fin n)) → (I → K) → (I → K) → ℝ

def substring {K : Type*} {n : ℕ} (I : Finset (Fin n)) (x : Genome K n) : I → K :=
  fun i => x i

def replace {K : Type*} {n : ℕ} (I : Finset (Fin n)) (x : Genome K n)
    (y : I → K) : Genome K n :=
  fun i => if h : i ∈ I then y ⟨i, h⟩ else x i

noncomputable def marginal {K : Type*} [Fintype K] {n : ℕ}
    (p : Genome K n → ℝ) (I : Finset (Fin n)) (y : I → K) : ℝ := by
  classical
  exact ∑ x, if substring I x = y then p x else 0

/-- The nonlinear mutation–recombination forward equation, including both flux directions. -/
noncomputable def rhs {K : Type*} [Fintype K] {n : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (p : Genome K n → ℝ) (x : Genome K n) : ℝ := by
  classical
  exact (∑ i, ∑ a, (α i a (x i) * p (Function.update x i a) - α i (x i) a * p x)) +
    κ * ∑ I : Finset (Fin n), ∑ y : I → K,
      (φ I y (substring I x) * marginal p I (substring I x) * p (replace I x y) -
        φ I (substring I x) y * marginal p I y * p x)

def IsSolution {K : Type*} [Fintype K] {n : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (μ : ℝ → StdSimplex ℝ (Genome K n)) : Prop :=
  ContinuousOn μ (Set.Ici 0) ∧ ∀ t > 0, ∀ x,
    HasDerivAt (fun s => (μ s).weights x) (rhs α κ φ (μ t).weights x) t

abbrev Population (K : Type*) (n N : ℕ) := Fin (N + 1) → Genome K n

/-- Empirical law of the $N + 1$ labelled individuals. -/
noncomputable def empirical {K : Type*} {n N : ℕ} (z : Population K n N)
    (x : Genome K n) : ℝ := by
  classical
  exact (∑ a, if z a = x then (1 : ℝ) else 0) / (N + 1)

/-- Each individual mutates at the site rates. For each subset it meets a uniformly chosen
donor, including itself, and copies the donor substring at rate $\kappa\,\varphi$. -/
noncomputable def generator {K : Type*} [Fintype K] {n N : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (f : Population K n N → ℝ) (z : Population K n N) : ℝ := by
  classical
  exact (∑ a, ∑ i, ∑ b, α i (z a i) b *
      (f (Function.update z a (Function.update (z a) i b)) - f z)) +
    κ / (N + 1) * ∑ a, ∑ b, ∑ I : Finset (Fin n),
      φ I (substring I (z a)) (substring I (z b)) *
        (f (Function.update z a (replace I (z a) (substring I (z b)))) - f z)

/-- Invariance under the concrete finite-state continuous-time generator. -/
def IsStationary {K : Type*} [Fintype K] {n N : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (ρ : StdSimplex ℝ (Population K n N)) : Prop :=
  ∀ f : Population K n N → ℝ, ∑ z, ρ.weights z * generator α κ φ f z = 0

noncomputable def deviationProbability {K : Type*} [Fintype K] {n N : ℕ}
    (ρ : StdSimplex ℝ (Population K n N)) (q : StdSimplex ℝ (Genome K n))
    (ε : ℝ) : ℝ := by
  classical
  exact ∑ z, if ε ≤ ‖fun x => empirical z x - q.weights x‖ then ρ.weights z else 0

/-- For a law $\rho$ on populations of $N + 1$ labelled individuals and genomes $x_1, \dots, x_m$,
the average under $\rho$ of the product over $j$ of the empirical frequency of $x_j$: the
probability that $m$ individuals drawn independently and uniformly, with replacement, from a
population distributed according to $\rho$ carry the genomes $x_1, \dots, x_m$, in this order. -/
noncomputable def sampleProbability {K : Type*} [Fintype K] {n N m : ℕ}
    (ρ : StdSimplex ℝ (Population K n N)) (x : Fin m → Genome K n) : ℝ :=
  ∑ z, ρ.weights z * ∏ j, empirical z (x j)

/-! ## Identities for the forward field -/

private lemma substring_replace {K : Type*} {n : ℕ} (I : Finset (Fin n))
    (x : Genome K n) (y : I → K) : substring I (replace I x y) = y := by
  funext i
  simp [substring, replace, i.property]

private lemma replace_replace {K : Type*} {n : ℕ} (I : Finset (Fin n))
    (x : Genome K n) (u v : I → K) : replace I (replace I x u) v = replace I x v := by
  funext i
  by_cases hi : i ∈ I <;> simp [replace, hi]

private lemma replace_substring {K : Type*} {n : ℕ} (I : Finset (Fin n))
    (x : Genome K n) : replace I x (substring I x) = x := by
  funext i
  by_cases hi : i ∈ I <;> simp [replace, substring, hi]

private def exchange {X A : Type*} (get : X → A) (put : X → A → X)
    (hget : ∀ x a, get (put x a) = a) (hput : ∀ x a, put (put x a) (get x) = x) :
    X × A ≃ X × A where
  toFun w := (put w.1 w.2, get w.1)
  invFun w := (put w.1 w.2, get w.1)
  left_inv w := Prod.ext (hput w.1 w.2) (hget w.1 w.2)
  right_inv w := Prod.ext (hput w.1 w.2) (hget w.1 w.2)

private lemma sum_exchange {X A : Type*} [Fintype X] [Fintype A]
    (get : X → A) (put : X → A → X) (hget : ∀ x a, get (put x a) = a)
    (hput : ∀ x a, put (put x a) (get x) = x) (f : X → A → ℝ) :
    (∑ x, ∑ a, f (put x a) (get x)) = ∑ x, ∑ a, f x a := by
  simpa only [Fintype.sum_prod_type, exchange, Equiv.coe_fn_mk] using
    (exchange get put hget hput).sum_comp (fun w => f w.1 w.2)

private lemma flux_pairing {X A : Type*} [Fintype X] [Fintype A]
    (get : X → A) (put : X → A → X) (hget : ∀ x a, get (put x a) = a)
    (hput : ∀ x a, put (put x a) (get x) = x) (w : X → A → ℝ) (f : X → ℝ) :
    (∑ x, f x * ∑ a, (w (put x a) (get x) - w x a)) =
      ∑ x, ∑ a, w x a * (f (put x a) - f x) := by
  have h := sum_exchange get put hget hput (fun x a => f (put x a) * w x a)
  simp only [hput] at h
  simp only [mul_sum, mul_sub, sum_sub_distrib]
  rw [h]
  congr 1 <;> apply sum_congr rfl <;> intro x _ <;>
    apply sum_congr rfl <;> intro a _ <;> ring

private lemma sum_marginal {K : Type*} [Fintype K] {n : ℕ}
    (p : Genome K n → ℝ) (I : Finset (Fin n)) (f : (I → K) → ℝ) :
    (∑ y, marginal p I y * f y) = ∑ x, p x * f (substring I x) := by
  classical
  simp only [marginal, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_mul, eq_comm]

private noncomputable def mutPair {K : Type*} [Fintype K] {n : ℕ}
    (α : Fin n → K → K → ℝ) (p f : Genome K n → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ x, ∑ a, α i (x i) a * p x * (f (Function.update x i a) - f x)

private noncomputable def recPair {K : Type*} [Fintype K] {n : ℕ}
    (φ : Similarity K n) (I : Finset (Fin n)) (p f : Genome K n → ℝ) : ℝ :=
  ∑ x, ∑ z, φ I (substring I x) (substring I z) * (p x * p z) *
    (f (replace I x (substring I z)) - f x)

private lemma rhs_pairing {K : Type*} [Fintype K] {n : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n) (p f : Genome K n → ℝ) :
    (∑ x, f x * rhs α κ φ p x) = mutPair α p f + κ * ∑ I, recPair φ I p f := by
  classical
  have hm (i : Fin n) := flux_pairing (fun (x : Genome K n) => x i)
    (fun x a => Function.update x i a) (fun x a => Function.update_self i a x)
    (fun x a => by rw [Function.update_idem, Function.update_eq_self])
    (fun x a => α i (x i) a * p x) f
  have hr (I : Finset (Fin n)) := flux_pairing (substring I) (replace I)
    (substring_replace I) (fun x a => by rw [replace_replace, replace_substring])
    (fun x a => φ I (substring I x) a * marginal p I a * p x) f
  have hr' (I : Finset (Fin n)) :
      (∑ x, f x * ∑ a, (φ I a (substring I x) * marginal p I (substring I x) *
        p (replace I x a) - φ I (substring I x) a * marginal p I a * p x)) =
        recPair φ I p f := by
    calc
      _ = ∑ x, ∑ a, φ I (substring I x) a * marginal p I a * p x *
          (f (replace I x a) - f x) := by simpa only [substring_replace] using hr I
      _ = _ := by
        unfold recPair
        apply sum_congr rfl
        intro x _
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          sum_marginal p I (fun a => φ I (substring I x) a * p x *
            (f (replace I x a) - f x))
  unfold rhs mutPair
  simp only [mul_add, sum_add_distrib]
  congr 1
  · simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by
      simpa only [Function.update_self, mul_sum] using hm i
  · simp_rw [← mul_assoc, mul_comm (f _) κ, mul_assoc κ, ← mul_sum]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun I _ => by simpa only [mul_sum] using hr' I

private lemma rhs_sum_zero {K : Type*} [Fintype K] {n : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n) (p : Genome K n → ℝ) :
    ∑ x, rhs α κ φ p x = 0 := by
  simpa [mutPair, recPair] using rhs_pairing α κ φ p (fun _ => 1)

private lemma rhs_nonneg_of_zero {K : Type*} [Fintype K] {n : ℕ}
    {α : Fin n → K → K → ℝ} {κ : ℝ} {φ : Similarity K n}
    (hα : ∀ i a b, 0 ≤ α i a b) (hκ : 0 ≤ κ) (hφ : ∀ I u v, 0 ≤ φ I u v)
    {p : Genome K n → ℝ} (hp : ∀ x, 0 ≤ p x) {x : Genome K n} (hx : p x = 0) :
    0 ≤ rhs α κ φ p x := by
  have hm (I : Finset (Fin n)) (y : I → K) : 0 ≤ marginal p I y := by
    classical
    exact sum_nonneg fun z _ => by split_ifs <;> simp [hp]
  simp only [rhs, hx, mul_zero, sub_zero]
  exact add_nonneg (sum_nonneg fun i _ => sum_nonneg fun a _ => mul_nonneg (hα i a _) (hp _))
    (mul_nonneg hκ (sum_nonneg fun I _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hφ I y _) (hm I _)) (hp _)))

private lemma contDiff_rhs {K : Type*} [Fintype K] {n : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n) :
    ContDiff ℝ 1 (rhs α κ φ) := by
  classical
  apply contDiff_pi.mpr
  intro x
  have hm (I : Finset (Fin n)) (y : I → K) :
      ContDiff ℝ 1 (fun p : Genome K n → ℝ => marginal p I y) := by
    unfold marginal
    apply ContDiff.sum
    intro z _
    by_cases hz : substring I z = y <;> simp only [hz, ite_true, ite_false] <;> fun_prop
  unfold rhs
  fun_prop

/-! ## Stationary laws and forward solutions -/

private lemma simplex_sum {X : Type*} [Fintype X] (p : StdSimplex ℝ X) :
    ∑ x, p.weights x = 1 := by
  have h := p.total
  change p.weights.sum (fun _ r => r) = 1 at h
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private lemma exists_stationary_jumps {X J : Type*} [Fintype X] [Fintype J] [Nonempty X]
    (next : X → J → X) (rate : X → J → ℝ) (h : ∀ x j, 0 ≤ rate x j) :
    ∃ p : StdSimplex ℝ X, ∀ f : X → ℝ,
      ∑ x, p.weights x * ∑ j, rate x j * (f (next x j) - f x) = 0 := by
  classical
  let L := 1 + ∑ x, ∑ j, rate x j
  have hsum (x : X) : ∑ j, rate x j < L := by
    have hh := single_le_sum (f := fun x => ∑ j, rate x j)
      (fun y _ => sum_nonneg fun j _ => h y j) (mem_univ x)
    dsimp [L]
    linarith
  have hL : 0 < L := lt_of_le_of_lt (sum_nonneg fun j _ => h (Classical.choice ‹_›) j)
    (hsum (Classical.choice ‹_›))
  let P : Matrix X X ℝ := fun x y =>
    (if y = x then 1 - (∑ j, rate x j) / L else 0) +
      ∑ j, if y = next x j then rate x j / L else 0
  have row (x : X) (f : X → ℝ) :
      ∑ y, P x y * f y = f x + (∑ j, rate x j * (f (next x j) - f x)) / L := by
    simp only [P, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun y j =>
      if y = next x j then rate x j / L * f y else 0)]
    simp only [sum_ite_eq', mem_univ, ite_true, mul_sub, sum_sub_distrib,
      div_mul_eq_mul_div, ← sum_div, ← sum_mul]
    ring
  have hP : P ∈ Matrix.rowStochastic ℝ X := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · apply add_nonneg
      · split_ifs
        · linarith [(div_le_one hL).2 (hsum x).le]
        · exact le_rfl
      · exact sum_nonneg fun j _ => by
          split_ifs
          · exact div_nonneg (h x j) hL.le
          · exact le_rfl
    · simpa using row x (fun _ => 1)
  obtain ⟨p, hp, hp1, hπ⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hP
  refine ⟨StdSimplex.ofWeights p hp hp1, fun f => ?_⟩
  have htest : ∑ y, (p ᵥ* P) y * f y = ∑ y, p y * f y := by rw [hπ]
  simp only [Matrix.vecMul, dotProduct, sum_mul] at htest
  rw [sum_comm] at htest
  have hrow (x : X) : (∑ y, p x * P x y * f y) =
      p x * (f x + (∑ j, rate x j * (f (next x j) - f x)) / L) := by
    simpa only [mul_assoc, mul_sum] using congrArg (p x * ·) (row x f)
  simp only [hrow, mul_add] at htest
  rw [sum_add_distrib, add_eq_left] at htest
  simpa only [StdSimplex.ofWeights_weights, ← mul_div_assoc, ← sum_div, div_eq_zero_iff,
    hL.ne', or_false] using htest

private lemma site_equilibrium {K : Type*} [Fintype K] [Nonempty K] (α : K → K → ℝ)
    (hα : ∀ a b, 0 ≤ α a b) (hirr : ∀ a b, Relation.ReflTransGen (fun a b => 0 < α a b) a b) :
    ∃ q : StdSimplex ℝ K, (∀ b, 0 < q.weights b) ∧
      ∀ b, ∑ a, (α a b * q.weights a - α b a * q.weights b) = 0 := by
  classical
  obtain ⟨q, hq⟩ := exists_stationary_jumps (fun (_ : K) (b : K) => b) α hα
  have hs (b : K) : ∑ a, (α a b * q.weights a - α b a * q.weights b) = 0 := by
    have ht := hq (fun a => if a = b then 1 else 0)
    have hh (x : K) : (∑ j, α x j * ((if j = b then 1 else 0) -
        (if x = b then 1 else 0))) = α x b - (if x = b then ∑ j, α x j else 0) := by
      simp only [mul_sub, sum_sub_distrib]
      rw [← sum_mul]
      by_cases he : x = b <;> simp [mul_ite, he]
    change (∑ x, q.weights x * ∑ j : K, α x j * ((if j = b then 1 else 0) -
      (if x = b then 1 else 0))) = 0 at ht
    simp_rw [hh] at ht
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at ht
    simpa only [sum_sub_distrib, mul_comm (α _ _) (q.weights _), ← mul_sum] using ht
  obtain ⟨a, ha⟩ : ∃ a, 0 < q.weights a := by
    by_contra! hh
    have hz (a : K) : q.weights a = 0 := le_antisymm (hh a) (q.nonneg a)
    simpa [hz] using simplex_sum q
  refine ⟨q, fun b => ?_, hs⟩
  induction hirr a b with
  | refl => exact ha
  | @tail u v _ huv hu =>
    by_contra! hv
    have hz := le_antisymm hv (q.nonneg v)
    have hle := single_le_sum
      (f := fun w => α w v * q.weights w)
      (fun w _ => mul_nonneg (hα w v) (q.nonneg w)) (mem_univ u)
    have hv' := hs v
    simp only [hz, mul_zero, sub_zero] at hv'
    linarith [mul_pos huv hu]

private lemma solution_exists {K : Type*} [Fintype K] {n : ℕ}
    {α : Fin n → K → K → ℝ} {κ : ℝ} {φ : Similarity K n}
    (hα : ∀ i a b, 0 ≤ α i a b) (hκ : 0 ≤ κ) (hφ : ∀ I u v, 0 ≤ φ I u v)
    (p : StdSimplex ℝ (Genome K n)) :
    ∃ μ : ℝ → StdSimplex ℝ (Genome K n), μ 0 = p ∧ IsSolution α κ φ μ := by
  classical
  let clip (v : Genome K n → ℝ) (x : Genome K n) : ℝ :=
    Set.projIcc 0 1 zero_le_one (v x)
  have hclip (v : Genome K n → ℝ) : clip v ∈ Icc (0 : Genome K n → ℝ) 1 :=
    ⟨fun x => (Set.projIcc 0 1 zero_le_one (v x)).property.1,
      fun x => (Set.projIcc 0 1 zero_le_one (v x)).property.2⟩
  have hcl (v : Genome K n → ℝ) (hv : v ∈ Icc (0 : Genome K n → ℝ) 1) : clip v = v := by
    funext x
    simp only [clip, Set.projIcc_of_mem zero_le_one ⟨hv.1 x, hv.2 x⟩]
  have hclipLip : LipschitzWith 1 clip := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro x
    have h := (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).dist_le_mul (v x) (w x)
    exact (by simpa only [clip, Subtype.dist_eq, NNReal.coe_one, one_mul] using h :
      dist (clip v x) (clip w x) ≤ dist (v x) (w x)).trans (dist_le_pi_dist v w x)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : Genome K n → ℝ) 1))
    (contDiff_rhs α κ φ).locallyLipschitz.locallyLipschitzOn
  let F := rhs α κ φ ∘ clip
  have hF : LipschitzWith L F := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    exact (hL.dist_le_mul _ (hclip v) _ (hclip w)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hclipLip.dist_le_mul v w) L.coe_nonneg)
  let iter : ℕ → ℝ → Genome K n → ℝ :=
    Nat.rec (fun _ => p.weights) (fun _ v t => p.weights + ∫ s in 0..t, F (v s))
  obtain ⟨u, hu0, hu, _⟩ :=
    MathlibExt.Analysis.ODE.PicardIterationWanted.picard_iterates_converge
      (fun _ => F) 0 p.weights L (hF.continuous.comp continuous_snd) (fun _ => hF) iter
      rfl (fun _ _ => rfl)
  have hface (v : Genome K n → ℝ) (_ : ∀ x, 0 ≤ v x) (x : Genome K n) (hx : v x = 0) :
      0 ≤ F v x :=
    rhs_nonneg_of_zero hα hκ hφ (hclip v).1
      (by simp only [clip, hx, Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩])
  have hn (t : ℝ) (ht : 0 ≤ t) : ∀ x, 0 ≤ u t x :=
    MetaMathlibExt.orthant_invariant_of_boundary_nonneg hF.locallyLipschitz hface
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (fun r _ => hu r)
      (Set.mem_univ 0) (by rw [hu0]; exact p.nonneg) t (Set.mem_univ _) ht
  have hs (t : ℝ) : ∑ x, u t x = 1 := by
    have h := MetaMathlibExt.linear_invariant_of_hasDerivAt (F := F) (w := fun _ => 1)
      (fun y => by simp only [one_mul, F, Function.comp_apply, rhs_sum_zero])
      convex_univ (fun s _ => hu s) t (Set.mem_univ _) 0 (Set.mem_univ _)
    simpa only [one_mul, hu0, simplex_sum] using h
  have hu' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt u (rhs α κ φ (u t)) t := by
    have hb : u t ∈ Icc (0 : Genome K n → ℝ) 1 :=
      ⟨hn t ht, fun x => (single_le_sum (fun y _ => hn t ht y) (mem_univ x)).trans_eq (hs t)⟩
    simpa only [F, Function.comp_apply, hcl (u t) hb] using hu t
  let μ (t : ℝ) : StdSimplex ℝ (Genome K n) :=
    if ht : 0 ≤ t then StdSimplex.ofWeights (u t) (hn t ht) (hs t) else p
  have hm (t : ℝ) (ht : 0 ≤ t) (x : Genome K n) : (μ t).weights x = u t x := by
    simp [μ, ht]
  refine ⟨μ, ?_, ?_, fun t ht x => ?_⟩
  · ext x
    rw [hm 0 le_rfl, hu0]
  · apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).isInducing.continuousOn_iff.mpr
    apply continuousOn_pi.mpr
    intro x
    have hcont : ContinuousOn (fun t => u t x) (Ici 0) :=
      fun t ht => (hasDerivAt_pi.1 (hu t) x).continuousAt.continuousWithinAt
    exact hcont.congr fun t ht => hm t ht x
  · have he : (μ t).weights = u t := funext (hm t ht.le)
    rw [he]
    exact (hasDerivAt_pi.1 (hu' t ht.le) x).congr_of_eventuallyEq <|
      (show ∀ᶠ s in 𝓝 t, s ∈ Ioi (0 : ℝ) from Ioi_mem_nhds ht).mono
        fun s hs' => hm s (le_of_lt hs') x

/-! ## Product equilibrium and entropy dissipation -/

section Entropy

variable {K : Type*} [Fintype K] {n : ℕ}

private noncomputable def productLaw (q : Fin n → K → ℝ) (x : Genome K n) : ℝ :=
  ∏ i, q i (x i)

omit [Fintype K] in
private lemma productLaw_pos {q : Fin n → K → ℝ} (hq : ∀ i a, 0 < q i a)
    (x : Genome K n) : 0 < productLaw q x :=
  prod_pos fun i _ => hq i (x i)

private lemma productLaw_sum {q : Fin n → K → ℝ} (hq : ∀ i, ∑ a, q i a = 1) :
    ∑ x, productLaw q x = 1 := by
  classical
  simpa only [productLaw, hq, prod_const_one] using
    (Fintype.prod_sum (f := q)).symm

private lemma mutPair_productLaw (α : Fin n → K → K → ℝ) (q : Fin n → K → ℝ)
    (hq : ∀ i b, ∑ a, (α i a b * q i a - α i b a * q i b) = 0) (f : Genome K n → ℝ) :
    mutPair α (productLaw q) f = 0 := by
  classical
  unfold mutPair
  apply sum_eq_zero
  intro i _
  rw [← flux_pairing (fun (x : Genome K n) => x i) (fun x a => Function.update x i a)
    (fun x a => Function.update_self i a x)
    (fun x a => by rw [Function.update_idem, Function.update_eq_self])
    (fun x a => α i (x i) a * productLaw q x) f]
  apply sum_eq_zero
  intro x _
  have hfactor (a : K) :
      productLaw q (Function.update x i a) = (∏ j ∈ univ.erase i, q j (x j)) * q i a := by
    unfold productLaw
    rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have hx := hfactor (x i)
  rw [Function.update_eq_self] at hx
  simp only [Function.update_self, hfactor]
  rw [hx]
  simp_rw [mul_left_comm (α i _ _) _ _, ← mul_sub, ← mul_sum, hq, mul_zero]

private def cross (I : Finset (Fin n)) (w : Genome K n × Genome K n) :
    Genome K n × Genome K n :=
  (replace I w.1 (substring I w.2), replace I w.2 (substring I w.1))

omit [Fintype K] in
private lemma cross_involutive (I : Finset (Fin n)) :
    Function.Involutive (cross (K := K) I) := by
  intro w
  ext i <;> simp [cross, substring_replace, replace_replace, replace_substring]

private lemma sum_cross (I : Finset (Fin n)) (f : Genome K n → Genome K n → ℝ) :
    (∑ x, ∑ z, f (cross I (x, z)).1 (cross I (x, z)).2) = ∑ x, ∑ z, f x z := by
  simpa only [Fintype.sum_prod_type, Function.Involutive.toPerm, Equiv.coe_fn_mk] using
    Equiv.sum_comp ((cross_involutive (K := K) I).toPerm _) (fun w => f w.1 w.2)

omit [Fintype K] in
private lemma cross_productLaw (q : Fin n → K → ℝ) (I : Finset (Fin n))
    (w : Genome K n × Genome K n) :
    productLaw q (cross I w).1 * productLaw q (cross I w).2 =
      productLaw q w.1 * productLaw q w.2 := by
  simp only [productLaw, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ I <;> simp [cross, replace, substring, hi, mul_comm]

private lemma recPair_productLaw (φ : Similarity K n)
    (hsymm : ∀ I u v, φ I u v = φ I v u) (q : Fin n → K → ℝ)
    (I : Finset (Fin n)) (f : Genome K n → ℝ) : recPair φ I (productLaw q) f = 0 := by
  have h := sum_cross I (fun x z =>
    φ I (substring I x) (substring I z) * (productLaw q x * productLaw q z) * f x)
  simp only [cross_productLaw] at h
  simp only [cross, substring_replace] at h
  have hw (x z : Genome K n) := hsymm I (substring I z) (substring I x)
  simp only [hw] at h
  unfold recPair
  simp only [mul_sub, sum_sub_distrib]
  exact sub_eq_zero.mpr h

private lemma rhs_productLaw (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (hsymm : ∀ I u v, φ I u v = φ I v u) (q : Fin n → K → ℝ)
    (hq : ∀ i b, ∑ a, (α i a b * q i a - α i b a * q i b) = 0) (x : Genome K n) :
    rhs α κ φ (productLaw q) x = 0 := by
  classical
  have he := rhs_pairing α κ φ (productLaw q) (fun z => if z = x then 1 else 0)
  simpa [ite_mul, mutPair_productLaw α q hq, recPair_productLaw φ hsymm] using he

private lemma log_dissipation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ b - a - (Real.sqrt b - Real.sqrt a) ^ 2 := by
  have ha' := Real.sqrt_pos.2 ha
  have hb' := Real.sqrt_pos.2 hb
  have h := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  rw [Real.log_div hb'.ne' ha'.ne'] at h
  have ha₂ := Real.sq_sqrt ha.le
  have hb₂ := Real.sq_sqrt hb.le
  have hlog (u : ℝ) (hu : 0 < u) : Real.log u = 2 * Real.log (Real.sqrt u) := by
    have h := Real.log_pow (Real.sqrt u) 2
    simpa [Real.sq_sqrt hu.le] using h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * a by positivity)
  have hh' : 2 * a * (Real.sqrt b / Real.sqrt a) = 2 * Real.sqrt a * Real.sqrt b := by
    field_simp
    nlinarith
  simp only [mul_sub, hh'] at hh
  rw [hlog a ha, hlog b hb]
  nlinarith

private noncomputable def dissipation (α : Fin n → K → K → ℝ)
    (q p : Genome K n → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ x, ∑ a, α i (x i) a * q x *
    (Real.sqrt (p (Function.update x i a) / q (Function.update x i a)) -
      Real.sqrt (p x / q x)) ^ 2

private lemma continuous_dissipation (α : Fin n → K → K → ℝ) (q : Genome K n → ℝ) :
    Continuous (dissipation α q) := by
  classical
  unfold dissipation
  fun_prop

private lemma dissipation_nonneg {α : Fin n → K → K → ℝ} {q : Genome K n → ℝ}
    (hα : ∀ i a b, 0 ≤ α i a b) (hq : ∀ x, 0 ≤ q x) (p : Genome K n → ℝ) :
    0 ≤ dissipation α q p :=
  sum_nonneg fun i _ => sum_nonneg fun x _ => sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (hα i (x i) a) (hq x)) (sq_nonneg _)

private lemma mutPair_log_le (α : Fin n → K → K → ℝ) (q : Fin n → K → ℝ)
    (hα : ∀ i a b, 0 ≤ α i a b) (hq : ∀ i a, 0 < q i a)
    (hstat : ∀ i b, ∑ a, (α i a b * q i a - α i b a * q i b) = 0)
    (p : Genome K n → ℝ) (hp : ∀ x, 0 < p x) :
    mutPair α p (fun x => Real.log (p x / productLaw q x)) ≤
      -dissipation α (productLaw q) p := by
  classical
  let r (x : Genome K n) := p x / productLaw q x
  have hr (x : Genome K n) : 0 < r x := div_pos (hp x) (productLaw_pos hq x)
  have hh := mutPair_productLaw α q hstat r
  have h : mutPair α p (fun x => Real.log (r x)) ≤
      mutPair α (productLaw q) r - dissipation α (productLaw q) p := by
    unfold mutPair dissipation
    simp only [← sum_sub_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
    have he : productLaw q x * r x = p x := by
      simp [r, mul_div_cancel₀, (productLaw_pos hq x).ne']
    have hl := mul_le_mul_of_nonneg_left (log_dissipation (hr x) (hr (Function.update x i a)))
      (mul_nonneg (hα i (x i) a) (productLaw_pos hq x).le)
    rw [mul_sub (_ * _), ← mul_assoc, mul_assoc (α i (x i) a), he] at hl
    exact hl
  rw [hh, zero_sub] at h
  exact h

private lemma recPair_log_le (φ : Similarity K n)
    (hφ : ∀ I u v, 0 ≤ φ I u v) (hsymm : ∀ I u v, φ I u v = φ I v u)
    (q : Fin n → K → ℝ) (hq : ∀ i a, 0 < q i a)
    (I : Finset (Fin n)) (p : Genome K n → ℝ) (hp : ∀ x, 0 < p x) :
    recPair φ I p (fun x => Real.log (p x / productLaw q x)) ≤ 0 := by
  let v (x : Genome K n) := Real.log (p x / productLaw q x)
  let W (x z : Genome K n) := φ I (substring I x) (substring I z)
  let F (x z : Genome K n) := W x z * (p x * p z) *
    (v (cross I (x, z)).1 - v x)
  have hflip : (∑ x, ∑ z, F z x) = ∑ x, ∑ z, F x z := sum_comm
  have hpair : (∑ x, ∑ z, (F x z + F z x)) = 2 * recPair φ I p v := by
    simp only [sum_add_distrib, hflip, two_mul]
    rfl
  have hbound (x z : Genome K n) :
      F x z + F z x ≤ W x z * (p (cross I (x, z)).1 * p (cross I (x, z)).2 - p x * p z) := by
    have hpq (u : Genome K n) := (productLaw_pos hq u).ne'
    have hlog (u w : Genome K n) :
        v u + v w = Real.log (p u * p w) - Real.log (productLaw q u * productLaw q w) := by
      simp only [v, Real.log_div (hp _).ne' (hpq _), Real.log_mul (hp _).ne' (hp _).ne',
        Real.log_mul (hpq _) (hpq _)]
      ring
    have hc : v (cross I (x, z)).1 - v x + (v (cross I (x, z)).2 - v z) =
        Real.log (p (cross I (x, z)).1 * p (cross I (x, z)).2) - Real.log (p x * p z) := by
      have h₁ := hlog (cross I (x, z)).1 (cross I (x, z)).2
      rw [cross_productLaw] at h₁
      linarith [hlog x z]
    have hh : F x z + F z x = W x z * (p x * p z) *
        (v (cross I (x, z)).1 - v x + (v (cross I (x, z)).2 - v z)) := by
      simp only [F, W, cross, hsymm I (substring I z) (substring I x)]
      ring
    rw [hh, hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((log_dissipation (mul_pos (hp x) (hp z)) (mul_pos (hp _) (hp _))).trans
        (sub_le_self _ (sq_nonneg _))) (hφ I _ _)
  have hcancel : (∑ x, ∑ z, W x z *
      (p (cross I (x, z)).1 * p (cross I (x, z)).2 - p x * p z)) = 0 := by
    have h := sum_cross I (fun x z => W x z * (p x * p z))
    have hw (x z : Genome K n) : W (cross I (x, z)).1 (cross I (x, z)).2 = W x z := by
      simp only [W, cross, substring_replace]
      exact hsymm I _ _
    simp only [hw] at h
    simp only [mul_sub, sum_sub_distrib, h, sub_self]
  have h := sum_le_sum fun x (_ : x ∈ univ) =>
    sum_le_sum fun z (_ : z ∈ univ) => hbound x z
  rw [hpair, hcancel] at h
  linarith

private lemma entropy_drift (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (hα : ∀ i a b, 0 ≤ α i a b) (hκ : 0 ≤ κ) (hφ : ∀ I u v, 0 ≤ φ I u v)
    (hsymm : ∀ I u v, φ I u v = φ I v u) (q : Fin n → K → ℝ)
    (hq : ∀ i a, 0 < q i a) (hstat : ∀ i b, ∑ a, (α i a b * q i a - α i b a * q i b) = 0)
    (p : Genome K n → ℝ) (hp : ∀ x, 0 < p x) :
    (∑ x, Real.log (p x / productLaw q x) * rhs α κ φ p x) ≤
      -dissipation α (productLaw q) p := by
  rw [rhs_pairing]
  exact add_le_of_le_of_nonpos (mutPair_log_le α q hα hq hstat p hp)
    (mul_nonpos_of_nonneg_of_nonpos hκ
      (sum_nonpos fun I _ => recPair_log_le φ hφ hsymm q hq I p hp))

private lemma dissipation_eq_zero_imp {α : Fin n → K → K → ℝ} {q p : Genome K n → ℝ}
    (hα : ∀ i a b, 0 ≤ α i a b)
    (hirr : ∀ i a b, Relation.ReflTransGen (fun a b => 0 < α i a b) a b)
    (hq : ∀ x, 0 < q x) (hp : ∀ x, 0 ≤ p x) (hqsum : ∑ x, q x = 1)
    (hpsum : ∑ x, p x = 1) (h : dissipation α q p = 0) : p = q := by
  classical
  let r (x : Genome K n) := Real.sqrt (p x / q x)
  let E (i : Fin n) (x : Genome K n) (a : K) :=
    α i (x i) a * q x * (r (Function.update x i a) - r x) ^ 2
  have hE (i : Fin n) (x : Genome K n) (a : K) : 0 ≤ E i x a :=
    mul_nonneg (mul_nonneg (hα _ _ _) (hq x).le) (sq_nonneg _)
  have hz (i : Fin n) (x : Genome K n) (a : K) : E i x a = 0 := by
    change ∑ i, ∑ x, ∑ a, E i x a = 0 at h
    have hi := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg fun x _ => sum_nonneg fun a _ => hE i x a)).1 h i (mem_univ i)
    have hx := (sum_eq_zero_iff_of_nonneg
      (fun x _ => sum_nonneg fun a _ => hE i x a)).1 hi x (mem_univ x)
    exact (sum_eq_zero_iff_of_nonneg (fun a _ => hE i x a)).1 hx a (mem_univ a)
  have hstep (x : Genome K n) (i : Fin n) (a : K) (ha : 0 < α i (x i) a) :
      r (Function.update x i a) = r x := by
    have he := hz i x a
    unfold E at he
    have he' := (mul_eq_zero.mp he).resolve_left (mul_pos ha (hq x)).ne'
    nlinarith [sq_nonneg (r (Function.update x i a) - r x)]
  have hupdate (x : Genome K n) (i : Fin n) (b : K) : r (Function.update x i b) = r x := by
    induction hirr i (x i) b with
    | refl => rw [Function.update_eq_self]
    | @tail a b _ hab ih =>
      have hh := hstep (Function.update x i a) i b (by simpa using hab)
      rw [Function.update_idem] at hh
      exact hh.trans ih
  have hconst (x y : Genome K n) : r y = r x := by
    have hI (I : Finset (Fin n)) : r (replace I x (substring I y)) = r x := by
      induction I using Finset.induction_on with
      | empty =>
        have he : replace ∅ x (substring ∅ y) = x := by funext i; simp [replace]
        rw [he]
      | @insert i I hi ih =>
        have he : replace (insert i I) x (substring (insert i I) y) =
            Function.update (replace I x (substring I y)) i (y i) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [replace, substring]
          · simp [replace, substring, hj]
        exact (congrArg r he).trans ((hupdate _ _ _).trans ih)
    have he : replace univ x (substring univ y) = y := by funext i; simp [replace, substring]
    simpa only [he] using hI univ
  obtain ⟨x⟩ : Nonempty (Genome K n) := by
    by_contra! hh
    simp at hqsum
  let c := r x ^ 2
  have he (y : Genome K n) : p y = c * q y := by
    have hs : (r y) ^ 2 = p y / q y := Real.sq_sqrt (div_nonneg (hp y) (hq y).le)
    rw [hconst x y] at hs
    exact ((div_eq_iff (hq y).ne').1 hs.symm)
  have hc : c = 1 := by simpa only [he, ← mul_sum, hqsum, mul_one] using hpsum
  funext y
  simp [he y, hc]

end Entropy

/-! ## A smooth entropy approximation on the closed simplex -/

private def simplexSet (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {p | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

private lemma simplexSet_le_one {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : p ∈ simplexSet X) (x : X) : p x ≤ 1 :=
  (single_le_sum (fun y _ => hp.1 y) (mem_univ x)).trans_eq hp.2

private lemma isCompact_simplexSet (X : Type*) [Fintype X] : IsCompact (simplexSet X) := by
  have hc : simplexSet X = Ici (0 : X → ℝ) ∩ {p | ∑ x, p x = 1} := rfl
  apply (isCompact_Icc (a := (0 : X → ℝ)) (b := 1)).of_isClosed_subset
  · rw [hc]
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  · intro p hp
    exact ⟨hp.1, simplexSet_le_one hp⟩

private noncomputable def entropy {X : Type*} [Fintype X] (q p : X → ℝ) : ℝ :=
  ∑ x, (p x * Real.log (p x) - p x * Real.log (q x))

private lemma continuous_entropy {X : Type*} [Fintype X] (q : X → ℝ) :
    Continuous (entropy q) := by
  unfold entropy
  exact continuous_finsetSum _ fun x _ =>
    (Real.continuous_mul_log.comp (continuous_apply x)).sub
      ((continuous_apply x).mul continuous_const)

private lemma hasDerivAt_entropy {X : Type*} [Fintype X] {q : X → ℝ}
    {p : ℝ → X → ℝ} {v : X → ℝ} {t : ℝ}
    (hp : ∀ x, 0 < p t x) (hq : ∀ x, 0 < q x)
    (hd : ∀ x, HasDerivAt (fun s => p s x) (v x) t) (hv : ∑ x, v x = 0) :
    HasDerivAt (fun s => entropy q (p s))
      (∑ x, Real.log (p t x / q x) * v x) t := by
  have d (x : X) : HasDerivAt (fun s => p s x * Real.log (p s x) - p s x * Real.log (q x))
      ((1 + Real.log (p t x)) * v x - v x * Real.log (q x)) t :=
    (by
      have h := (Real.hasDerivAt_mul_log (hp x).ne').comp t (hd x)
      simpa only [Function.comp_def, Pi.sub_def, add_comm (Real.log (p t x)) 1] using
        h.sub ((hd x).mul_const (Real.log (q x))))
  have he (x : X) : (1 + Real.log (p t x)) * v x - v x * Real.log (q x) =
      v x + Real.log (p t x / q x) * v x := by
    rw [Real.log_div (hp x).ne' (hq x).ne']
    ring
  have hs := HasDerivAt.fun_sum (u := univ) fun x _ => d x
  simpa only [entropy, he, sum_add_distrib, hv, zero_add] using hs

private lemma eventually_entropy_drift {K : Type*} [Fintype K] {n : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (hα : ∀ i a b, 0 ≤ α i a b) (hκ : 0 ≤ κ) (hφ : ∀ I u v, 0 ≤ φ I u v)
    (hsymm : ∀ I u v, φ I u v = φ I v u) (q : Fin n → K → ℝ)
    (hq : ∀ i a, 0 < q i a) (hstat : ∀ i b, ∑ a, (α i a b * q i a - α i b a * q i b) = 0)
    (hqsum : ∀ i, ∑ a, q i a = 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ simplexSet (Genome K n),
      (∑ x, Real.log ((p x + δ * productLaw q x) / productLaw q x) * rhs α κ φ p x) ≤
        -dissipation α (productLaw q) p + η := by
  let Q := productLaw q
  let D := dissipation α Q
  let B := Icc (0 : Genome K n → ℝ) 2
  have hQ (x : Genome K n) : 0 < Q x := productLaw_pos hq x
  have hQs : Q ∈ simplexSet (Genome K n) := ⟨fun x => (hQ x).le, productLaw_sum hqsum⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact B from isCompact_Icc)
    (contDiff_rhs α κ φ).locallyLipschitz.locallyLipschitzOn
  have huD := (show IsCompact B from isCompact_Icc).uniformContinuousOn_of_continuous
    (show ContinuousOn D B from (continuous_dissipation α Q).continuousOn)
  obtain ⟨r, hr, hD⟩ := Metric.uniformContinuousOn_iff.mp huD (η / 2) (by positivity)
  let C := ∑ x, |Real.log (2 / Q x)|
  have hsmall : Tendsto (fun δ : ℝ => (L : ℝ) * ‖Q‖ * (Fintype.card (Genome K n) : ℝ) *
      (|δ * Real.log δ| + |δ| * C)) (𝓝 0) (𝓝 0) := by
    have h := Real.continuous_mul_log.continuousAt (x := (0 : ℝ))
    have hc : ContinuousAt (fun δ : ℝ => (L : ℝ) * ‖Q‖ * (Fintype.card (Genome K n) : ℝ) *
        (|δ * Real.log δ| + |δ| * C)) 0 :=
      continuousAt_const.mul (h.abs.add (continuousAt_id.abs.mul continuousAt_const))
    simpa using hc.tendsto
  have he1 := (hsmall.eventually (Iio_mem_nhds (show 0 < η / 2 by positivity))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have he2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ * ‖Q‖ < r := by
    have h : Tendsto (fun δ : ℝ => δ * ‖Q‖) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ => δ * ‖Q‖) := by fun_prop
      simpa only [zero_mul] using (hc.tendsto 0)
    exact nhdsWithin_le_nhds (h (Iio_mem_nhds hr))
  filter_upwards [self_mem_nhdsWithin, he1, he2,
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 from nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))]
    with δ hδ hδerr hδr hδ1 p hp
  have hδpos : 0 < δ := hδ
  let u := p + δ • Q
  have hu (x : Genome K n) : 0 < u x := add_pos_of_nonneg_of_pos (hp.1 x) (mul_pos hδpos (hQ x))
  have hup (x : Genome K n) : u x ≤ 2 := by
    change p x + δ * Q x ≤ 2
    linarith [simplexSet_le_one hp x, simplexSet_le_one hQs x,
      mul_le_mul_of_nonneg_right hδ1.le (hQ x).le]
  have huB : u ∈ B := ⟨fun x => (hu x).le, hup⟩
  have hpB : p ∈ B := ⟨hp.1, fun x => (simplexSet_le_one hp x).trans (by norm_num)⟩
  have hnorm : ‖u - p‖ = δ * ‖Q‖ := by simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
  have hDp := hD u huB p hpB (by rwa [dist_eq_norm, hnorm])
  have hDle : D p ≤ D u + η / 2 := by
    rw [Real.dist_eq, abs_lt] at hDp
    linarith [hDp.1]
  have hdiff (x : Genome K n) : |rhs α κ φ p x - rhs α κ φ u x| ≤ (L : ℝ) * (δ * ‖Q‖) := by
    have hx := norm_le_pi_norm (rhs α κ φ u - rhs α κ φ p) x
    have h := hx.trans (hL.norm_sub_le huB hpB)
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm (rhs α κ φ u x), hnorm] using h
  have hlog (x : Genome K n) : |Real.log (u x / Q x)| ≤ |Real.log δ| + C := by
    have hlo : δ ≤ u x / Q x := (le_div_iff₀ (hQ x)).2
      (le_add_of_nonneg_left (hp.1 x))
    have hhi := div_le_div_of_nonneg_right (hup x) (hQ x).le
    have hc := single_le_sum (f := fun y => |Real.log (2 / Q y)|)
      (fun y _ => abs_nonneg _) (mem_univ x)
    have hc0 : 0 ≤ C := sum_nonneg fun x _ => abs_nonneg _
    have hneg := neg_abs_le (Real.log δ)
    have habs := le_abs_self (Real.log (2 / Q x))
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [Real.log_le_log hδpos hlo]
    · linarith [Real.log_le_log (div_pos (hu x) (hQ x)) hhi, abs_nonneg (Real.log δ)]
  have herr : (∑ x, Real.log (u x / Q x) * (rhs α κ φ p x - rhs α κ φ u x)) < η / 2 := by
    have hs : (∑ x, Real.log (u x / Q x) * (rhs α κ φ p x - rhs α κ φ u x)) ≤
        ∑ _x : Genome K n, (|Real.log δ| + C) * ((L : ℝ) * (δ * ‖Q‖)) := by
      refine sum_le_sum fun x _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hlog x) (hdiff x) (abs_nonneg _) (by positivity)
    refine hs.trans_lt ?_
    simp only [sum_const, nsmul_eq_mul, card_univ]
    simp only [abs_mul, abs_of_pos hδpos] at hδerr
    exact lt_of_eq_of_lt (by ring) hδerr
  simp only [mul_sub, sum_sub_distrib] at herr
  have h := entropy_drift α κ φ hα hκ hφ hsymm q hq hstat u hu
  change (∑ x, Real.log (u x / Q x) * rhs α κ φ p x) ≤ -D p + η
  linarith

private lemma entropy_gap {X : Type*} [Fintype X] {q p : X → ℝ}
    (hq : ∀ x, 0 < q x) (hqsum : ∑ x, q x = 1) (hp : p ∈ simplexSet X) :
    0 ≤ entropy q p ∧ (entropy q p = 0 → p = q) := by
  have h (x : X) : (Real.sqrt (q x) - Real.sqrt (p x)) ^ 2 ≤
      p x * Real.log (p x) - p x * Real.log (q x) - p x + q x := by
    rcases (hp.1 x).eq_or_lt with hx | hx
    · simp only [← hx, Real.sqrt_zero, sub_zero, Real.sq_sqrt (hq x).le, zero_mul,
        sub_self, zero_add]
      exact le_rfl
    · linarith [log_dissipation hx (hq x)]
  have hE : (∑ x, (Real.sqrt (q x) - Real.sqrt (p x)) ^ 2) ≤ entropy q p := by
    have hs := sum_le_sum fun x (_ : x ∈ univ) => h x
    simpa only [sum_add_distrib, sum_sub_distrib, hp.2, hqsum, sub_add_cancel, entropy] using hs
  have hN : 0 ≤ ∑ x, (Real.sqrt (q x) - Real.sqrt (p x)) ^ 2 :=
    sum_nonneg fun x _ => sq_nonneg _
  refine ⟨hN.trans hE, fun hz => ?_⟩
  funext x
  have he := (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (Real.sqrt (q x) -
    Real.sqrt (p x)))).1 (le_antisymm (hE.trans_eq hz) hN) x (mem_univ x)
  have hs : Real.sqrt (q x) = Real.sqrt (p x) := by nlinarith
  have hs' : Real.sqrt (p x) ^ 2 = Real.sqrt (q x) ^ 2 := congrArg (fun r : ℝ => r ^ 2) hs.symm
  rwa [Real.sq_sqrt (hq x).le, Real.sq_sqrt (hp.1 x)] at hs'

private lemma uniform_gap {X : Type*} [Fintype X] {q : X → ℝ}
    {g : (X → ℝ) → ℝ} (hg : Continuous g)
    (hpos : ∀ p ∈ simplexSet X, p ≠ q → 0 < g p)
    {S : Set (X → ℝ)} (hS : IsClosed S) (hqS : q ∉ S) :
    ∃ c > 0, ∀ p ∈ simplexSet X, p ∈ S → c ≤ g p := by
  by_cases hne : (simplexSet X ∩ S).Nonempty
  · obtain ⟨p, hp, hmin⟩ := ((isCompact_simplexSet X).inter_right hS).exists_isMinOn hne
      hg.continuousOn
    exact ⟨g p, hpos p hp.1 (fun h => hqS (h ▸ hp.2)), fun _ hp' hS' => hmin ⟨hp', hS'⟩⟩
  · exact ⟨1, zero_lt_one, fun p hp hS' => (hne ⟨p, hp, hS'⟩).elim⟩

private lemma entropy_interval_le {X : Type*} [Fintype X] {q : X → ℝ} (hq : ∀ x, 0 < q x)
    {F : (X → ℝ) → X → ℝ} (hF : ∀ p, ∑ x, F p x = 0)
    {D : (X → ℝ) → ℝ}
    (hbound : ∀ η > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ simplexSet X,
      (∑ x, Real.log ((p x + δ * q x) / q x) * F p x) ≤ -D p + η)
    {u : ℝ → X → ℝ} (hu : ∀ t, u t ∈ simplexSet X) (hc : ContinuousOn u (Ici 0))
    (hd : ∀ t > 0, ∀ x, HasDerivAt (fun s => u s x) (F (u t) x) t)
    {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hD : ∀ t ∈ Set.Ioo a b, d ≤ D (u t)) :
    entropy q (u b) ≤ entropy q (u a) - d * (b - a) := by
  have he (η : ℝ) (hη : 0 < η) : entropy q (u b) ≤ entropy q (u a) + (η - d) * (b - a) := by
    have ht (t : ℝ) : Tendsto (fun δ : ℝ => entropy q (u t + δ • q))
        (𝓝[>] 0) (𝓝 (entropy q (u t))) := by
      have h : ContinuousAt (fun δ : ℝ => entropy q (u t + δ • q)) 0 :=
        (continuous_entropy q).continuousAt.comp
          (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto (ht b) ((ht a).add_const ((η - d) * (b - a))) ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hbound η hη] with δ hδ hδb
    have hpos (t : ℝ) (x : X) : 0 < (u t + δ • q) x :=
      add_pos_of_nonneg_of_pos ((hu t).1 x) (mul_pos hδ (hq x))
    let g (t : ℝ) := entropy q (u t + δ • q) - (η - d) * t
    have hgc : ContinuousOn g (Icc a b) :=
      (((continuous_entropy q).comp_continuousOn (hc.add continuousOn_const)).sub
        (continuousOn_const.mul continuousOn_id)).mono fun _ ht => ha.trans ht.1
    have hgd (t : ℝ) (ht : t ∈ Set.Ioo a b) :
        HasDerivAt g ((∑ x, Real.log ((u t x + δ * q x) / q x) * F (u t) x) - (η - d)) t := by
      have hlin : HasDerivAt (fun t => (η - d) * t) (η - d) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (η - d)
      exact (hasDerivAt_entropy (hpos t) hq (fun x =>
        (hd t (ha.trans_lt ht.1) x).add_const (δ * q x)) (hF (u t))).sub hlin
    have hg : AntitoneOn g (Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hgc
        (fun t ht => (hgd t (by rwa [← interior_Icc])).hasDerivWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      linarith [hδb (u t) (hu t), hD t ht]
    have h := hg (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    dsimp only [g] at h
    linarith only [h]
  have ht : Tendsto (fun η : ℝ => entropy q (u a) + (η - d) * (b - a))
      (𝓝[>] 0) (𝓝 (entropy q (u a) - d * (b - a))) := by
    have h : ContinuousAt (fun η : ℝ => entropy q (u a) + (η - d) * (b - a)) 0 := by fun_prop
    simpa only [zero_sub, neg_mul, ← sub_eq_add_neg] using h.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
    ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).mono he)

private lemma trajectory_converges {X : Type*} [Fintype X] {q : X → ℝ} (hq : ∀ x, 0 < q x)
    (hqsum : ∑ x, q x = 1) {D : (X → ℝ) → ℝ} (hcD : Continuous D)
    (hD : ∀ p ∈ simplexSet X, 0 ≤ D p) (hD' : ∀ p ∈ simplexSet X, D p = 0 → p = q)
    {u : ℝ → X → ℝ} (hu : ∀ t, u t ∈ simplexSet X)
    (hdrop : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ d : ℝ,
      (∀ t ∈ Set.Ioo a b, d ≤ D (u t)) →
      entropy q (u b) ≤ entropy q (u a) - d * (b - a)) : Tendsto u atTop (𝓝 q) := by
  have hE (p : X → ℝ) (hp : p ∈ simplexSet X) := entropy_gap hq hqsum hp
  have hEq : entropy q q = 0 := by simp [entropy]
  have hEpos (p : X → ℝ) (hp : p ∈ simplexSet X) (hne : p ≠ q) : 0 < entropy q p :=
    lt_of_le_of_ne (hE p hp).1 (fun h => hne ((hE p hp).2 h.symm))
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨c, hc, hcE⟩ := uniform_gap (continuous_entropy q) hEpos
    (S := {p | ε ≤ dist p q}) (isClosed_le continuous_const (continuous_id.dist continuous_const))
    (by simpa using hε)
  obtain ⟨d, hd, hdD⟩ := uniform_gap hcD
    (fun p hp hne => lt_of_le_of_ne (hD p hp) (fun h => hne (hD' p hp h.symm)))
    (S := {p | c ≤ entropy q p}) (isClosed_le continuous_const (continuous_entropy q))
    (by simpa [hEq] using hc)
  obtain ⟨a, ha, haE⟩ : ∃ a ≥ 0, entropy q (u a) < c := by
    by_contra! hh
    let b := (entropy q (u 0) + 1) / d
    have hb : 0 ≤ b := div_nonneg (by linarith [(hE _ (hu 0)).1]) hd.le
    have h := hdrop 0 b le_rfl hb d (fun t ht => hdD _ (hu t) (hh t ht.1.le))
    have he : d * b = entropy q (u 0) + 1 := by
      dsimp [b]
      field_simp
    linarith [(hE _ (hu b)).1]
  refine ⟨a, fun b hb => lt_of_not_ge fun hfar => ?_⟩
  have h := hdrop a b ha hb 0 (fun t _ => hD _ (hu t))
  linarith [hcE _ (hu b) hfar]

private lemma entropy_increment_le {X : Type*} [Fintype X] {q p p' : X → ℝ}
    (hq : ∀ x, 0 < q x) (hp : p ∈ simplexSet X) (hp' : p' ∈ simplexSet X)
    {δ e : ℝ} (hδ : 0 < δ) (he : 0 ≤ e) (hclose : ∀ x, |p' x - p x| ≤ e) :
    entropy q (p' + δ • q) - entropy q (p + δ • q) ≤
      (∑ x, (p' x - p x) * Real.log ((p x + δ * q x) / q x)) +
        (∑ x, (δ * q x)⁻¹) * e ^ 2 := by
  have hstep (x : X) :
      let a := p x + δ * q x
      let b := p' x + δ * q x
      (b * Real.log b - b * Real.log (q x)) - (a * Real.log a - a * Real.log (q x)) ≤
        (p' x - p x) * Real.log (a / q x) + (p' x - p x) + (δ * q x)⁻¹ * e ^ 2 := by
    dsimp only
    let a := p x + δ * q x
    let b := p' x + δ * q x
    have ha : 0 < a := add_pos_of_nonneg_of_pos (hp.1 x) (mul_pos hδ (hq x))
    have hb : 0 < b := add_pos_of_nonneg_of_pos (hp'.1 x) (mul_pos hδ (hq x))
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    have hm := mul_le_mul_of_nonneg_left h hb.le
    have hr : b * (b / a - 1) = (b - a) + a⁻¹ * (b - a) ^ 2 := by
      field_simp
      ring
    rw [hr] at hm
    have hd : b - a = p' x - p x := by dsimp [a, b]; ring
    have hsq : (b - a) ^ 2 ≤ e ^ 2 := by
      rw [hd]
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg he] using hclose x)
    have hi : a⁻¹ ≤ (δ * q x)⁻¹ :=
      inv_anti₀ (mul_pos hδ (hq x)) (le_add_of_nonneg_left (hp.1 x))
    have hmul := mul_le_mul hi hsq (sq_nonneg _) (inv_nonneg.mpr (mul_nonneg hδ.le (hq x).le))
    change _ ≤ (p' x - p x) * Real.log (a / q x) + _ + _
    rw [Real.log_div ha.ne' (hq x).ne', ← hd]
    linarith only [hm, hmul]
  have hs := sum_le_sum (fun x (_ : x ∈ univ) => hstep x)
  simpa only [entropy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
    sum_sub_distrib, hp.2, hp'.2, sub_self, add_zero, sum_mul] using hs

/-! ## The finite-population generator -/

section Population

variable {K : Type*} [Fintype K] {n N : ℕ}

private lemma stationary_exists [Nonempty K]
    {α : Fin n → K → K → ℝ} {κ : ℝ} {φ : Similarity K n}
    (hα : ∀ i a b, 0 ≤ α i a b) (hκ : 0 ≤ κ) (hφ : ∀ I u v, 0 ≤ φ I u v)
    (N : ℕ) : ∃ ρ : StdSimplex ℝ (Population K n N), IsStationary α κ φ ρ := by
  classical
  let J := (Fin (N + 1) × Fin n × K) ⊕ (Fin (N + 1) × Fin (N + 1) × Finset (Fin n))
  let next (z : Population K n N) (j : J) :=
    j.elim (fun ⟨a, i, b⟩ => Function.update z a (Function.update (z a) i b))
      (fun ⟨a, b, I⟩ => Function.update z a (replace I (z a) (substring I (z b))))
  let rate (z : Population K n N) (j : J) :=
    j.elim (fun ⟨a, i, b⟩ => α i (z a i) b)
      (fun ⟨a, b, I⟩ => κ / (N + 1) * φ I (substring I (z a)) (substring I (z b)))
  obtain ⟨ρ, hρ⟩ := exists_stationary_jumps next rate (fun z j => by
    cases j with
    | inl j => exact hα _ _ _
    | inr j => exact mul_nonneg (div_nonneg hκ (by positivity)) (hφ _ _ _))
  refine ⟨ρ, fun f => ?_⟩
  simpa only [generator, J, next, rate, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← mul_sum] using hρ f

private lemma empirical_pairing (z : Population K n N) (f : Genome K n → ℝ) :
    ∑ x, empirical z x * f x = (∑ a, f (z a)) / (N + 1) := by
  classical
  unfold empirical
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp [ite_mul, eq_comm]

omit [Fintype K] in
private lemma empirical_nonneg (z : Population K n N) (x : Genome K n) : 0 ≤ empirical z x := by
  classical
  exact div_nonneg (sum_nonneg fun a _ => by split_ifs <;> norm_num) (by positivity)

private lemma empirical_sum (z : Population K n N) : ∑ x, empirical z x = 1 := by
  have h := empirical_pairing z (fun _ => 1)
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  simpa [hN, Nat.cast_succ] using h

private lemma empirical_update_pairing (z : Population K n N) (a : Fin (N + 1))
    (y : Genome K n) (f : Genome K n → ℝ) :
    (∑ x, empirical (Function.update z a y) x * f x) - (∑ x, empirical z x * f x) =
      (f y - f (z a)) / (N + 1) := by
  classical
  simp only [empirical_pairing, ← sub_div, ← sum_sub_distrib]
  congr 1
  rw [← sum_erase_add _ _ (mem_univ a), Function.update_self]
  rw [sum_eq_zero fun b hb => by rw [Function.update_of_ne (ne_of_mem_erase hb), sub_self],
    zero_add]

private lemma generator_empirical_pairing (α : Fin n → K → K → ℝ) (κ : ℝ)
    (φ : Similarity K n) (f : Genome K n → ℝ) (z : Population K n N) :
    generator α κ φ (fun z => ∑ x, empirical z x * f x) z =
      ∑ x, f x * rhs α κ φ (empirical z) x := by
  classical
  rw [rhs_pairing]
  unfold generator mutPair recPair
  simp only [empirical_update_pairing]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [sum_comm]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simpa only [← sum_div, ← mul_div_assoc, mul_assoc, mul_left_comm, mul_comm] using
      (empirical_pairing z (fun x => α i (x i) b * (f (Function.update x i b) - f x))).symm
  · have hh (I : Finset (Fin n)) :
        (∑ x, ∑ y, φ I (substring I x) (substring I y) *
          (empirical z x * empirical z y) * (f (replace I x (substring I y)) - f x)) =
          (∑ a, ∑ b, φ I (substring I (z a)) (substring I (z b)) *
            (f (replace I (z a) (substring I (z b))) - f (z a))) / (N + 1) / (N + 1) := by
      let g (x y : Genome K n) :=
        φ I (substring I x) (substring I y) * (f (replace I x (substring I y)) - f x)
      simp only [show ∀ x y, φ I (substring I x) (substring I y) *
        (empirical z x * empirical z y) * (f (replace I x (substring I y)) - f x) =
          empirical z x * (empirical z y * g x y) from fun x y => by dsimp [g]; ring]
      simp_rw [← mul_sum, empirical_pairing, ← sum_div]
      rfl
    let G (I : Finset (Fin n)) (a b : Fin (N + 1)) :=
      φ I (substring I (z a)) (substring I (z b)) *
        (f (replace I (z a) (substring I (z b))) - f (z a))
    have hs : (∑ a, ∑ b, ∑ I, G I a b) = ∑ I, ∑ a, ∑ b, G I a b := by
      calc
        _ = ∑ a, ∑ I, ∑ b, G I a b := sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    simp_rw [hh, ← mul_div_assoc, ← sum_div]
    change κ / (N + 1) * ((∑ a, ∑ b, ∑ I, G I a b) / (N + 1)) = _
    rw [hs]
    ring

omit [Fintype K] in
private lemma empirical_update_close (z : Population K n N) (a : Fin (N + 1))
    (y x : Genome K n) :
    |empirical (Function.update z a y) x - empirical z x| ≤ ((N : ℝ) + 1)⁻¹ := by
  classical
  unfold empirical
  rw [← sub_div, ← sum_sub_distrib, ← sum_erase_add _ _ (mem_univ a), Function.update_self]
  have he : (∑ b ∈ univ.erase a, ((if Function.update z a y b = x then (1 : ℝ) else 0) -
      (if z b = x then 1 else 0))) = 0 := by
    apply sum_eq_zero
    intro b hb
    rw [Function.update_of_ne (ne_of_mem_erase hb), sub_self]
  rw [he, zero_add, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N + 1), ← one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  split_ifs <;> norm_num

private lemma generator_entropy_le (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (hα : ∀ i a b, 0 ≤ α i a b) (hκ : 0 ≤ κ) (hφ : ∀ I u v, 0 ≤ φ I u v)
    {q : Genome K n → ℝ} (hq : ∀ x, 0 < q x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ (N : ℕ) (z : Population K n N),
      generator α κ φ (fun w => entropy q (empirical w + δ • q)) z ≤
        (∑ x, Real.log ((empirical z x + δ * q x) / q x) * rhs α κ φ (empirical z) x) +
          C / (N + 1) := by
  classical
  let A := ∑ x : Genome K n, ∑ i, ∑ a, α i (x i) a
  let B := ∑ x : Genome K n, ∑ y : Genome K n, ∑ I, φ I (substring I x) (substring I y)
  have hA (x : Genome K n) : ∑ i, ∑ a, α i (x i) a ≤ A :=
    single_le_sum (fun y _ => sum_nonneg fun i _ => sum_nonneg fun a _ => hα i (y i) a)
      (mem_univ x)
  have hB (x y : Genome K n) : ∑ I, φ I (substring I x) (substring I y) ≤ B :=
    (single_le_sum (fun z _ => sum_nonneg fun I _ => hφ I (substring I x) (substring I z))
      (mem_univ y)).trans
      (single_le_sum (fun w _ => sum_nonneg fun z _ => sum_nonneg fun I _ =>
        hφ I (substring I w) (substring I z)) (mem_univ x))
  have hA0 : 0 ≤ A := sum_nonneg fun x _ => sum_nonneg fun i _ => sum_nonneg fun a _ => hα i (x i) a
  have hB0 : 0 ≤ B := sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun I _ => hφ I _ _
  let H := ∑ x, (δ * q x)⁻¹
  have hH : 0 ≤ H := sum_nonneg fun x _ => inv_nonneg.mpr (mul_nonneg hδ.le (hq x).le)
  refine ⟨(A + κ * B) * H, by positivity, fun N z => ?_⟩
  let M := (N : ℝ) + 1
  let e := H * M⁻¹ ^ 2
  let f (x : Genome K n) := Real.log ((empirical z x + δ * q x) / q x)
  let g (z : Population K n N) := ∑ x, empirical z x * f x
  let E (z : Population K n N) := entropy q (empirical z + δ • q)
  have hstep (a : Fin (N + 1)) (y : Genome K n) :
      E (Function.update z a y) - E z ≤ g (Function.update z a y) - g z + e := by
    simpa only [E, g, e, H, f, sum_sub_distrib, sub_mul] using
      entropy_increment_le hq ⟨empirical_nonneg z, empirical_sum z⟩
        ⟨empirical_nonneg (Function.update z a y), empirical_sum (Function.update z a y)⟩
        hδ (show 0 ≤ M⁻¹ by positivity) (empirical_update_close z a y)
  rw [← generator_empirical_pairing α κ φ f z]
  change generator α κ φ E z ≤ generator α κ φ g z + _
  let MA := ∑ a : Fin (N + 1), ∑ i, ∑ b, α i (z a i) b
  let RB := ∑ a : Fin (N + 1), ∑ b : Fin (N + 1), ∑ I, φ I (substring I (z a)) (substring I (z b))
  have hm : MA ≤ M * A := by
    simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_succ, M] using
      (sum_le_sum fun a (_ : a ∈ univ) => hA (z a) :
        (∑ a : Fin (N + 1), ∑ i, ∑ b, α i (z a i) b) ≤ ∑ _a : Fin (N + 1), A)
  have hr : RB ≤ M * (M * B) := by
    simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_succ, M] using
      (sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => hB (z a) (z b) :
        RB ≤ ∑ _a : Fin (N + 1), ∑ _b : Fin (N + 1), B)
  have he0 : 0 ≤ e := by positivity
  have hh : generator α κ φ E z ≤ generator α κ φ g z + (MA + κ / M * RB) * e := by
    have hm' := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun i (_ : i ∈ univ) =>
      sum_le_sum fun b (_ : b ∈ univ) =>
        mul_le_mul_of_nonneg_left (hstep a (Function.update (z a) i b)) (hα i (z a i) b)
    have hr' := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) =>
      sum_le_sum fun I (_ : I ∈ univ) =>
        mul_le_mul_of_nonneg_left (hstep a (replace I (z a) (substring I (z b))))
          (hφ I (substring I (z a)) (substring I (z b)))
    have ht := add_le_add hm' (mul_le_mul_of_nonneg_left hr'
      (div_nonneg hκ (by positivity : 0 ≤ M)))
    simp only [mul_add, sum_add_distrib, ← sum_mul] at ht
    unfold generator
    change _ ≤ _ + (MA + κ / M * RB) * e
    convert ht using 1
    dsimp only [MA, RB]
    ring
  refine hh.trans (add_le_add_right ?_ _)
  calc
    _ ≤ (M * A + κ / M * (M * (M * B))) * e :=
      mul_le_mul_of_nonneg_right (add_le_add hm (mul_le_mul_of_nonneg_left hr
        (div_nonneg hκ (by positivity)))) he0
    _ = _ := by
      change _ = _ / M
      dsimp [e]
      have hM : M ≠ 0 := by positivity
      field_simp

private lemma deviation_tendsto (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (hα : ∀ i a b, 0 ≤ α i a b) (hκ : 0 ≤ κ) (hφ : ∀ I u v, 0 ≤ φ I u v)
    {q : StdSimplex ℝ (Genome K n)} (hq : ∀ x, 0 < q.weights x)
    {D : (Genome K n → ℝ) → ℝ} (hcD : Continuous D)
    (hD : ∀ p ∈ simplexSet (Genome K n), 0 ≤ D p)
    (hD' : ∀ p ∈ simplexSet (Genome K n), D p = 0 → p = q.weights)
    (hbound : ∀ η > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ simplexSet (Genome K n),
      (∑ x, Real.log ((p x + δ * q.weights x) / q.weights x) * rhs α κ φ p x) ≤ -D p + η)
    (ρ : (N : ℕ) → StdSimplex ℝ (Population K n N))
    (hρ : ∀ N, IsStationary α κ φ (ρ N)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => deviationProbability (ρ N) q ε) atTop (𝓝 0) := by
  classical
  obtain ⟨c, hc, hgap⟩ := uniform_gap hcD
    (fun p hp hne => lt_of_le_of_ne (hD p hp) (fun h => hne (hD' p hp h.symm)))
    (S := {p | ε ≤ ‖p - (q.weights : Genome K n → ℝ)‖})
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    (by simpa using hε)
  apply Metric.tendsto_atTop.mpr
  intro γ hγ
  let η := c * γ / 2
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hdrift⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (hbound η hη)).exists
  obtain ⟨C, _, hgen⟩ := generator_entropy_le α κ φ hα hκ hφ hq hδ
  have hlim : Tendsto (fun N : ℕ => C / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop)
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using h.const_mul C
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hlim (Iio_mem_nhds hη))
  refine ⟨L, fun N hN => ?_⟩
  have hprob (z : Population K n N) : empirical z ∈ simplexSet (Genome K n) :=
    ⟨empirical_nonneg z, empirical_sum z⟩
  have hE := hρ N (fun z => entropy (q.weights : Genome K n → ℝ) (empirical z + δ • q.weights))
  have h1 : (∑ z, (ρ N).weights z * D (empirical z)) ≤ η + C / (N + 1) := by
    have h := sum_le_sum fun z (_ : z ∈ univ) =>
      mul_le_mul_of_nonneg_left
        ((hgen N z).trans (add_le_add_left (hdrift (empirical z) (hprob z)) _)) ((ρ N).nonneg z)
    rw [hE] at h
    simp only [mul_add, sum_add_distrib, mul_neg, sum_neg_distrib, ← sum_mul, simplex_sum,
      one_mul] at h
    linarith only [h]
  have h2 : c * deviationProbability (ρ N) q ε ≤ ∑ z, (ρ N).weights z * D (empirical z) := by
    unfold deviationProbability
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    split_ifs with hz
    · rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hgap _ (hprob z) hz) ((ρ N).nonneg z)
    · exact (mul_zero c).le.trans (mul_nonneg ((ρ N).nonneg z) (hD _ (hprob z)))
  have h0 : 0 ≤ deviationProbability (ρ N) q ε := sum_nonneg fun z _ => by
    split_ifs
    · exact (ρ N).nonneg _
    · exact le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  apply lt_of_mul_lt_mul_left _ hc.le
  have hh := hL N hN
  change C / ((N : ℝ) + 1) < η at hh
  dsimp only [η] at h1 hh
  linarith only [h1, h2, hh]

private lemma sample_tendsto {q : StdSimplex ℝ (Genome K n)}
    (ρ : (N : ℕ) → StdSimplex ℝ (Population K n N))
    (hρ : ∀ ε > 0, Tendsto (fun N => deviationProbability (ρ N) q ε) atTop (𝓝 0))
    (m : ℕ) (x : Fin m → Genome K n) :
    Tendsto (fun N => sampleProbability (ρ N) x) atTop (𝓝 (∏ j, q.weights (x j))) := by
  classical
  let G (p : Genome K n → ℝ) := ∏ j, p (x j)
  have hcG : Continuous G := by unfold G; fun_prop
  have hG (p : Genome K n → ℝ) (hp : p ∈ simplexSet (Genome K n)) : 0 ≤ G p ∧ G p ≤ 1 :=
    ⟨prod_nonneg fun j _ => hp.1 (x j),
      prod_le_one₀ (fun j _ => hp.1 (x j)) (fun j _ => simplexSet_le_one hp (x j))⟩
  let Q : Genome K n → ℝ := q.weights
  have hQ := hG Q ⟨q.nonneg, simplex_sum q⟩
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨r, hr, hsmall⟩ := Metric.continuousAt_iff.mp (hcG.continuousAt (x := Q))
    (ε / 2) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((hρ r hr) (Iio_mem_nhds (show 0 < ε / 2 by positivity)))
  refine ⟨L, fun N hN => ?_⟩
  change dist (∑ z, (ρ N).weights z * G (empirical z)) (G Q) < ε
  rw [Real.dist_eq, ← one_mul (G Q), ← simplex_sum (ρ N), sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  have hstep (z : Population K n N) :
      |(ρ N).weights z * G (empirical z) - (ρ N).weights z * G Q| ≤
        (ρ N).weights z * (ε / 2) + if r ≤ ‖empirical z - Q‖ then (ρ N).weights z else 0 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ((ρ N).nonneg z)]
    split_ifs with hz
    · have he := hG (empirical z) ⟨empirical_nonneg z, empirical_sum z⟩
      have hh : |G (empirical z) - G Q| ≤ 1 := abs_le.mpr ⟨by linarith [he.1, hQ.2],
        by linarith [he.2, hQ.1]⟩
      exact (mul_le_of_le_one_right ((ρ N).nonneg z) hh).trans
        (le_add_of_nonneg_left (mul_nonneg ((ρ N).nonneg z) (by positivity)))
    · rw [add_zero]
      have hh := hsmall (x := empirical z) (by rw [dist_eq_norm]; exact lt_of_not_ge hz)
      rw [Real.dist_eq] at hh
      exact mul_le_mul_of_nonneg_left hh.le ((ρ N).nonneg z)
  have he := sum_le_sum fun z (_ : z ∈ univ) => hstep z
  rw [sum_add_distrib, ← sum_mul, simplex_sum, one_mul] at he
  have hh := hL N hN
  change deviationProbability (ρ N) q r < ε / 2 at hh
  change _ ≤ ε / 2 + deviationProbability (ρ N) q r at he
  exact he.trans_lt (by linarith only [hh])

end Population

/-- **No stable subspecies from mutation and symmetric similarity-dependent recombination.**
For a finite nonempty alphabet and finitely many sites, nonnegative mutation rates with each
site chain irreducible, and any nonnegative recombination intensity and symmetric nonnegative
substring similarity, the forward equation has exactly one equilibrium. It is the product of
the single-site mutation stationary laws, and every initial law has a trajectory and every
trajectory converges to it. Stationary empirical frequencies for the individual process
`generator` converge in probability to this equilibrium as population size tends to infinity.
Every fixed number of genomes sampled uniformly with replacement has limiting joint law equal
to the product of the equilibrium laws. The indexing `N + 1` excludes empty populations.

Irreducibility means reachability by positive-rate directed mutation paths; mutation need not
be reversible. No monotonicity of similarity is assumed beyond nonnegativity and symmetry.
The biological conclusion concerns this mutation–recombination mechanism; drift, selection,
and asymmetric mechanisms can yield clustering. `Flow.lasalle` is the supplied invariance
principle for the entropy argument, not an additional assumption on the model.

S. A. Pirogov, A. N. Rybko, A. S. Kalinina and M. S. Gelfand,
"Recombination processes and non-linear Markov chains", Journal of Computational Biology 23
(2016), 711–717, https://doi.org/10.1089/cmb.2016.0051;
arXiv:1312.7653, Section 2, https://doi.org/10.48550/arXiv.1312.7653. -/
public theorem mutation_recombination_global_convergence
    (K : Type*) [Fintype K] [Nonempty K] (n : ℕ)
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (hα : ∀ i a b, 0 ≤ α i a b)
    (hirr : ∀ i a b, Relation.ReflTransGen (fun a b => 0 < α i a b) a b)
    (hκ : 0 ≤ κ) (hφ : ∀ I u v, 0 ≤ φ I u v)
    (hsymm : ∀ I u v, φ I u v = φ I v u) :
    ∃ q : StdSimplex ℝ (Genome K n),
      (∀ p : StdSimplex ℝ (Genome K n), (∀ x, rhs α κ φ p.weights x = 0) ↔ p = q) ∧
      (∃ qSite : Fin n → StdSimplex ℝ K,
        (∀ i b, ∑ a, (α i a b * (qSite i).weights a - α i b a * (qSite i).weights b) = 0) ∧
        ∀ x, q.weights x = ∏ i, (qSite i).weights (x i)) ∧
      (∀ p : StdSimplex ℝ (Genome K n),
        ∃ μ : ℝ → StdSimplex ℝ (Genome K n), μ 0 = p ∧ IsSolution α κ φ μ) ∧
      (∀ μ : ℝ → StdSimplex ℝ (Genome K n),
        IsSolution α κ φ μ → Tendsto μ atTop (𝓝 q)) ∧
      (∀ N : ℕ, ∃ ρ : StdSimplex ℝ (Population K n N), IsStationary α κ φ ρ) ∧
      (∀ ρ : (N : ℕ) → StdSimplex ℝ (Population K n N),
        (∀ N, IsStationary α κ φ (ρ N)) →
        (∀ ε > 0, Tendsto (fun N => deviationProbability (ρ N) q ε) atTop (𝓝 0)) ∧
        ∀ (m : ℕ) (x : Fin m → Genome K n),
          Tendsto (fun N => sampleProbability (ρ N) x) atTop (𝓝 (∏ j, q.weights (x j))))
    := by
  classical
  choose qSite hpos hstat using fun i => site_equilibrium (α i) (hα i) (hirr i)
  let Q := productLaw fun i => (qSite i).weights
  have hQ : ∀ x, 0 < Q x := productLaw_pos hpos
  have hQsum : ∑ x, Q x = 1 := productLaw_sum (fun i => simplex_sum (qSite i))
  let q : StdSimplex ℝ (Genome K n) := StdSimplex.ofWeights Q (fun x => (hQ x).le) hQsum
  have hq : (q.weights : Genome K n → ℝ) = Q :=
    funext (StdSimplex.ofWeights_weights _ _ _)
  let D := dissipation α Q
  have hDc : Continuous D := continuous_dissipation α Q
  have hD₀ (p : Genome K n → ℝ) (_ : p ∈ simplexSet (Genome K n)) : 0 ≤ D p :=
    dissipation_nonneg hα (fun x => (hQ x).le) p
  have hDq (p : Genome K n → ℝ) (hp : p ∈ simplexSet (Genome K n)) (he : D p = 0) : p = Q :=
    dissipation_eq_zero_imp hα hirr hQ hp.1 hQsum hp.2 he
  have hbound := fun η hη => eventually_entropy_drift α κ φ hα hκ hφ hsymm
    (fun i => (qSite i).weights) hpos hstat (fun i => simplex_sum (qSite i)) (η := η) hη
  have hconv (μ : ℝ → StdSimplex ℝ (Genome K n)) (hμ : IsSolution α κ φ μ) :
      Tendsto μ atTop (𝓝 q) := by
    let u (t : ℝ) : Genome K n → ℝ := (μ t).weights
    have hu (t : ℝ) : u t ∈ simplexSet (Genome K n) := ⟨(μ t).nonneg, simplex_sum (μ t)⟩
    have hc : ContinuousOn u (Ici 0) :=
      continuousOn_pi.mpr fun x => (StdSimplex.continuous_weights_apply ℝ x).comp_continuousOn hμ.1
    have hd (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (d : ℝ)
        (hle : ∀ t ∈ Set.Ioo a b, d ≤ D (u t)) :=
      entropy_interval_le hQ (rhs_sum_zero α κ φ) hbound hu hc hμ.2 ha hab hle
    have ht := trajectory_converges hQ hQsum hDc hD₀ hDq (u := u) hu hd
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).isInducing.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def, hq] using ht
  refine ⟨q, fun p => ⟨fun hp => ?_, fun hp => ?_⟩, ⟨qSite, hstat, congrFun hq⟩,
    solution_exists hα hκ hφ, hconv, stationary_exists hα hκ hφ, fun ρ hρ => ?_⟩
  · have hconst : IsSolution α κ φ (fun _ => p) :=
      ⟨continuousOn_const, fun t _ x => by simpa only [hp] using hasDerivAt_const t (p.weights x)⟩
    let _ : T2Space (StdSimplex ℝ (Genome K n)) :=
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
    exact tendsto_nhds_unique tendsto_const_nhds (hconv _ hconst)
  · rw [hp, hq]
    exact rhs_productLaw α κ φ hsymm _ hstat
  · have hd (ε : ℝ) (hε : 0 < ε) := deviation_tendsto α κ φ hα hκ hφ
      (by simpa only [hq] using hQ) hDc hD₀
      (fun p hp he => (hDq p hp he).trans hq.symm)
      (by simpa only [hq] using hbound) ρ hρ hε
    exact ⟨hd, sample_tendsto ρ hd⟩

end WantedExt.Biology.MutationRecombinationWanted
