/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.FiniteEnsembles

import Mathlib.Analysis.SpecialFunctions.Sigmoid
import MathlibExt.Analysis.SpecialFunctions.Softplus

/-!

# Fermi–Dirac occupation of independent modes

The grand-canonical ensemble of fermions on finitely many modes, as the canonical ensemble of
independent two-level systems.

## i. Overview

Finitely many subsystems, indexed by a finite type `K`, each with the finite state type `A` and
energies `e k : A → ℝ`, have joint states `x : K → A` and total energy `∑ k, e k (x k)`. At every
real inverse temperature `β`, the partition function of the total energy is the product of the
subsystems' partition functions, the Boltzmann probability of a joint state is the product of the
subsystems' Boltzmann probabilities of its components, and the sum of an observable of one
subsystem against the joint Boltzmann probabilities is its sum against that subsystem's own
Boltzmann probabilities. For two subsystems, with state types of their own, the first two
statements are `partitionFunction_combinedEnergy` and `boltzmannProb_combinedEnergy`. The
two-level system `twoLevelEnergy Δ` has the Boltzmann probabilities `1 / (exp (β * Δ) + 1)` in
state `1` and `1 - 1 / (exp (β * Δ) + 1)` in state `0`.

Fermions on finitely many one-particle modes `k : K` with energies `ε k`, each mode empty or singly
occupied, have the configurations `n : K → Fin 2`, with particle number `N n = ∑ k, n k` and energy
`E n = ∑ k, n k * ε k`. At inverse temperature `β` and chemical potential `μ`, the grand-canonical
weight of `n` is `exp (-β * (E n - μ * N n))`, and the grand partition function `Ξ μ` is the sum of
the weights. Since `E n - μ * N n = ∑ k, twoLevelEnergy (ε k - μ) (n k)`, the grand-canonical
ensemble is the canonical ensemble of independent two-level systems with level spacings `ε k - μ`:
`Ξ μ` is a product over the modes, and the modes are occupied independently, mode `k` with
probability `1 / (exp (β * (ε k - μ)) + 1)`. The Fermi–Dirac function
`x ↦ 1 / (exp (β * (x - μ)) + 1)` is Mathlib's logistic function `Real.sigmoid` at `β * (μ - x)`,
which gives its bounds, its derivative, its monotonicity and its limits. As a function of `μ`,
`log (Ξ μ)` is the sum over the modes of `Real.softplus (β * (μ - ε k))`, whose derivative is `β`
times the occupation probability of mode `k`.

`WantedExt.Physics.fermiDirac_occupation` keeps the full name, the statement and the docstring that
it had as a wanted statement, so that its page stays linked.

## ii. Key results

- `Chemistry.FiniteEnsembles.partitionFunction_sum_energies`,
  `Chemistry.FiniteEnsembles.boltzmannProb_sum_energies` : the partition function and the
  Boltzmann probabilities of finitely many independent subsystems multiply.
- `Chemistry.FiniteEnsembles.sum_boltzmannProb_sum_energies_mul` : an observable of one subsystem.
- `Chemistry.FiniteEnsembles.boltzmannProb_twoLevelEnergy_one_eq_one_div`,
  `Chemistry.FiniteEnsembles.boltzmannProb_twoLevelEnergy_zero_eq_one_sub` : the Boltzmann
  probabilities of a two-level system.
- `WantedExt.Physics.fermiDirac_occupation` : the Fermi–Dirac occupation of independent modes.

## iii. Table of contents

- A. Independent subsystems
- B. Two-level system
- C. Fermi–Dirac occupation of independent modes

## iv. References

- The statement and the source credit of `WantedExt.Physics.fermiDirac_occupation` are those of the
  wanted statement that it realizes; the other results are derived here.

-/

public section

open Filter Topology

namespace Chemistry.FiniteEnsembles

/-!

## A. Independent subsystems

-/

/-- **Partition function of finitely many independent subsystems.** Let $K$ and $A$ be finite
types, and for each $k \in K$ let $e_k : A \to \mathbb{R}$ be the energies of a subsystem with
state set $A$. A joint state is a function $x : K \to A$, with total energy
$\sum_{k \in K} e_k(x_k)$. For every real $\beta$, the partition function of the total energy is
the product of the partition functions of the subsystems:

$$\sum_{x : K \to A} e^{-\beta \sum_{k \in K} e_k(x_k)}
\;=\; \prod_{k \in K} \sum_{a \in A} e^{-\beta e_k(a)}.$$

Source: derived here. -/
lemma partitionFunction_sum_energies {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A]
    (e : K → A → ℝ) (β : ℝ) :
    partitionFunction (fun x : K → A => ∑ k, e k (x k)) β = ∏ k, partitionFunction (e k) β := by
  simp only [partitionFunction, Fintype.prod_sum, Finset.mul_sum, Real.exp_sum]

/-- **Boltzmann probabilities of finitely many independent subsystems.** Let $K$ and $A$ be
finite types, and for each $k \in K$ let $e_k : A \to \mathbb{R}$ be the energies of a subsystem
with state set $A$, so that a joint state $x : K \to A$ has total energy
$\sum_{k \in K} e_k(x_k)$. For every real $\beta$ and every joint state $x$, the Boltzmann
probability of $x$ for the total energy is the product over $k \in K$ of the Boltzmann
probabilities of the states $x_k$ for the energies $e_k$:

$$\frac{e^{-\beta \sum_{k \in K} e_k(x_k)}}{\sum_{y : K \to A} e^{-\beta \sum_{k \in K} e_k(y_k)}}
\;=\; \prod_{k \in K} \frac{e^{-\beta e_k(x_k)}}{\sum_{a \in A} e^{-\beta e_k(a)}}.$$

Source: derived here. -/
lemma boltzmannProb_sum_energies {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A]
    (e : K → A → ℝ) (β : ℝ) (x : K → A) :
    boltzmannProb (fun x : K → A => ∑ k, e k (x k)) β x = ∏ k, boltzmannProb (e k) β (x k) := by
  rw [boltzmannProb, partitionFunction_sum_energies, Finset.mul_sum, Real.exp_sum,
    ← Finset.prod_div_distrib]
  rfl

/-- **One subsystem among finitely many independent subsystems.** Let $K$ and $A$ be finite
types, and for each $j \in K$ let $e_j : A \to \mathbb{R}$ be the energies of a subsystem with
state set $A$, so that a joint state $x : K \to A$ has total energy
$E(x) = \sum_{j \in K} e_j(x_j)$. For a real $\beta$, let

$$P(x) = \frac{e^{-\beta E(x)}}{\sum_{y : K \to A} e^{-\beta E(y)}}, \qquad
p_k(a) = \frac{e^{-\beta e_k(a)}}{\sum_{b \in A} e^{-\beta e_k(b)}}$$

be the Boltzmann probabilities of the total energy and of the energies $e_k$ of the subsystem $k$.
Then for every $k \in K$ and every $h : A \to \mathbb{R}$,

$$\sum_{x : K \to A} P(x)\, h(x_k) = \sum_{a \in A} p_k(a)\, h(a);$$

$A$ may be empty, and then both sums are empty.

Source: derived here. -/
lemma sum_boltzmannProb_sum_energies_mul {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A]
    (e : K → A → ℝ) (β : ℝ) (k : K) (h : A → ℝ) :
    ∑ x : K → A, boltzmannProb (fun x : K → A => ∑ j, e j (x j)) β x * h (x k) =
      ∑ a, boltzmannProb (e k) β a * h a := by
  rcases isEmpty_or_nonempty A with hA | hA
  · have : IsEmpty (K → A) := ⟨fun x => isEmptyElim (x k)⟩
    simp
  · have key (x : K → A) : boltzmannProb (fun x : K → A => ∑ j, e j (x j)) β x * h (x k) =
        ∏ j, boltzmannProb (e j) β (x j) * (if j = k then h (x j) else 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k),
        boltzmannProb_sum_energies]
    simp_rw [key]
    rw [← Fintype.prod_sum (fun j a => boltzmannProb (e j) β a * if j = k then h a else 1),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Finset.prod_eq_one, mul_one]
    · simp
    · intro j hj
      simp [ite_eq_right (Finset.ne_of_mem_erase hj), sum_boltzmannProb_eq_one]

/-!

## B. Two-level system

-/

/-- **Boltzmann probability of state 1 of a two-level system.** For the two-level system with
energy $0$ in state $0$ and energy $\Delta \in \mathbb{R}$ in state $1$, and for every real
$\beta$, the Boltzmann probability of state $1$ is

$$\frac{e^{-\beta \Delta}}{1 + e^{-\beta \Delta}} = \frac{1}{e^{\beta \Delta} + 1}.$$

Source: derived here. -/
lemma boltzmannProb_twoLevelEnergy_one_eq_one_div (Δ β : ℝ) :
    boltzmannProb (twoLevelEnergy Δ) β 1 = 1 / (Real.exp (β * Δ) + 1) := by
  rw [boltzmannProb, partitionFunction_twoLevelEnergy, twoLevelEnergy_one, Real.exp_zero, neg_mul,
    Real.exp_neg]
  have : Real.exp (β * Δ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- **Boltzmann probability of state 0 of a two-level system.** For the two-level system with
energy $0$ in state $0$ and energy $\Delta \in \mathbb{R}$ in state $1$, and for every real
$\beta$, the Boltzmann probability of state $0$ is

$$\frac{1}{1 + e^{-\beta \Delta}} = 1 - \frac{1}{e^{\beta \Delta} + 1}.$$

Source: derived here. -/
lemma boltzmannProb_twoLevelEnergy_zero_eq_one_sub (Δ β : ℝ) :
    boltzmannProb (twoLevelEnergy Δ) β 0 = 1 - 1 / (Real.exp (β * Δ) + 1) := by
  rw [← boltzmannProb_twoLevelEnergy_one_eq_one_div, eq_sub_iff_add_eq,
    ← Fin.sum_univ_two (f := boltzmannProb (twoLevelEnergy Δ) β), sum_boltzmannProb_eq_one]

end Chemistry.FiniteEnsembles

namespace WantedExt.Physics

open Real Chemistry.FiniteEnsembles

/-!

## C. Fermi–Dirac occupation of independent modes

-/

-- The two-level energy of state `j` is `j * Δ`.
private lemma twoLevelEnergy_eq_mul (Δ : ℝ) (j : Fin 2) :
    twoLevelEnergy Δ j = ((j : ℕ) : ℝ) * Δ := by
  fin_cases j <;> simp

-- The Fermi–Dirac form `1 / (exp y + 1)` of the logistic function at `-y`.
private lemma one_div_exp_add_one_eq_sigmoid (y : ℝ) : 1 / (exp y + 1) = sigmoid (-y) := by
  rw [sigmoid_def, neg_neg, one_div, add_comm]

/-- Let `K` be a finite set of one-particle modes with energies `ε : K → ℝ`, let `β > 0` and
`μ : ℝ`. A configuration is `n : K → Fin 2`, with `n k` the occupation of mode `k`, particle number
`N n = ∑ k, n k` and energy `E n = ∑ k, n k * ε k`. Put `w n = exp (-β * (E n - μ * N n))`,
`Ξ = ∑ n, w n` and `P n = w n / Ξ`, that is, `Ξ` and `P` are the partition function
`Chemistry.FiniteEnsembles.partitionFunction` and the Boltzmann probabilities
`Chemistry.FiniteEnsembles.boltzmannProb` of the energy `E n - μ * N n` at inverse temperature `β`,
and let the Fermi–Dirac function be
`f ε = 1 / (exp (β * (ε - μ)) + 1)`. Then:

1. `Ξ = ∏ k, (1 + exp (-β * (ε k - μ)))`;
2. the occupations are independent under `P`, each equal to one with probability `f (ε k)`:
   `P n = ∏ k, (if n k = 1 then f (ε k) else 1 - f (ε k))` for every `n`, and the probability that
   `n k = 1` is `f (ε k)`;
3. `⟨N⟩ = ∑ k, f (ε k) = β⁻¹ * d/dμ (log Ξ)`, `⟨E⟩ = ∑ k, ε k * f (ε k)`, and
   `Var (n k) = f (ε k) * (1 - f (ε k)) = -β⁻¹ * f' (ε k)`, with `f'` the derivative of `f` in `ε`;
4. `0 < f < 1`, `f μ = 1 / 2`, `f` is strictly decreasing, and as `β → ∞` with `μ` fixed,
   `f ε → 1` for `ε < μ` and `f ε → 0` for `ε > μ`.

The averages are `P`-expectations. That at most one particle occupies a mode is the exclusion
principle. Whether a real gas behaves this way is an empirical question that the statement does not
address.

Source: "Fermi–Dirac statistics", Wikipedia, section "Grand canonical ensemble" (revision
1383119416). The originals, E. Fermi, *Zur Quantelung des idealen einatomigen Gases*, Zeitschrift
für Physik 36 (1926), 902–912, and P. A. M. Dirac, *On the theory of quantum mechanics*, Proceedings
of the Royal Society A 112 (1926), 661–677, are cited for attribution only and were not
consulted. -/
public theorem fermiDirac_occupation {K : Type*} [Fintype K] [DecidableEq K]
    (ε : K → ℝ) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    let N : (K → Fin 2) → ℝ := fun n => ∑ k, ((n k : ℕ) : ℝ)
    let E : (K → Fin 2) → ℝ := fun n => ∑ k, ((n k : ℕ) : ℝ) * ε k
    let Ξ : ℝ → ℝ := fun μ' =>
      Chemistry.FiniteEnsembles.partitionFunction (fun n => E n - μ' * N n) β
    let P : (K → Fin 2) → ℝ :=
      Chemistry.FiniteEnsembles.boltzmannProb (fun n => E n - μ * N n) β
    let f : ℝ → ℝ := fun x => 1 / (exp (β * (x - μ)) + 1)
    Ξ μ = ∏ k, (1 + exp (-β * (ε k - μ))) ∧
    ((∀ n, P n = ∏ k, if n k = 1 then f (ε k) else 1 - f (ε k)) ∧
      ∀ k, ∑ n ∈ Finset.univ.filter (fun n : K → Fin 2 => n k = 1), P n = f (ε k)) ∧
    (∑ n, P n * N n = ∑ k, f (ε k) ∧ ∑ k, f (ε k) = β⁻¹ * deriv (fun μ' => log (Ξ μ')) μ ∧
      ∑ n, P n * E n = ∑ k, ε k * f (ε k) ∧
      ∀ k, ∑ n, P n * ((n k : ℕ) : ℝ) ^ 2 - (∑ n, P n * ((n k : ℕ) : ℝ)) ^ 2 =
          f (ε k) * (1 - f (ε k)) ∧ f (ε k) * (1 - f (ε k)) = -β⁻¹ * deriv f (ε k)) ∧
    ((∀ x, 0 < f x ∧ f x < 1) ∧ f μ = 1 / 2 ∧ StrictAnti f ∧
      (∀ x < μ, Tendsto (fun b : ℝ => 1 / (exp (b * (x - μ)) + 1)) atTop (𝓝 1)) ∧
      (∀ x, μ < x → Tendsto (fun b : ℝ => 1 / (exp (b * (x - μ)) + 1)) atTop (𝓝 0))) := by
  intro N E Ξ P f
  -- Measured from `μ'`, the energy of a configuration is the sum of the two-level energies of its
  -- modes, with level spacings `ε k - μ'`.
  have hEN (μ' : ℝ) : (fun n => E n - μ' * N n) =
      fun n : K → Fin 2 => ∑ k, twoLevelEnergy (ε k - μ') (n k) := by
    funext n
    simp only [E, N, twoLevelEnergy_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hf (x : ℝ) : f x = sigmoid (β * (μ - x)) := by
    simp only [f, one_div_exp_add_one_eq_sigmoid]
    ring_nf
  have hPeq : P = boltzmannProb (fun n : K → Fin 2 => ∑ k, twoLevelEnergy (ε k - μ) (n k)) β := by
    simp only [P, hEN μ]
  -- The sum of an observable `h` of mode `k` against `P`.
  have hexp (k : K) (h : Fin 2 → ℝ) :
      ∑ n, P n * h (n k) = (1 - f (ε k)) * h 0 + f (ε k) * h 1 := by
    rw [hPeq, sum_boltzmannProb_sum_energies_mul, Fin.sum_univ_two,
      boltzmannProb_twoLevelEnergy_zero_eq_one_sub, boltzmannProb_twoLevelEnergy_one_eq_one_div]
  have hΞ (μ' : ℝ) : Ξ μ' = ∏ k, (1 + exp (-β * (ε k - μ'))) := by
    simp only [Ξ, hEN μ', partitionFunction_sum_energies, partitionFunction_twoLevelEnergy,
      Real.exp_zero]
  have hPprod (n : K → Fin 2) : P n = ∏ k, if n k = 1 then f (ε k) else 1 - f (ε k) := by
    rw [hPeq, boltzmannProb_sum_energies]
    refine Finset.prod_congr rfl fun k _ => ?_
    generalize n k = j
    fin_cases j
    · exact boltzmannProb_twoLevelEnergy_zero_eq_one_sub _ _
    · exact boltzmannProb_twoLevelEnergy_one_eq_one_div _ _
  have hmarg (k : K) :
      ∑ n ∈ Finset.univ.filter (fun n : K → Fin 2 => n k = 1), P n = f (ε k) := by
    have h := hexp k fun j => if j = 1 then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_filter, h]
    simp
  have hocc (k : K) : ∑ n, P n * ((n k : ℕ) : ℝ) = f (ε k) := by
    rw [hexp k fun j => ((j : ℕ) : ℝ)]
    simp
  have hocc2 (k : K) : ∑ n, P n * ((n k : ℕ) : ℝ) ^ 2 = f (ε k) := by
    rw [hexp k fun j => ((j : ℕ) : ℝ) ^ 2]
    simp
  have hN : ∑ n, P n * N n = ∑ k, f (ε k) := by
    simp only [N, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hocc k
  have hE : ∑ n, P n * E n = ∑ k, ε k * f (ε k) := by
    simp only [E, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hocc k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  -- `log Ξ` is a sum of softplus terms `log (1 + exp (β * (μ' - ε k)))`, whose derivatives are
  -- logistic.
  have hlogΞ : (fun μ' => log (Ξ μ')) = fun μ' => ∑ k, log (1 + exp (β * (μ' - ε k))) := by
    funext μ'
    rw [hΞ μ', Real.log_prod fun k _ => by positivity]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
  have hderivΞ : HasDerivAt (fun μ' => log (Ξ μ')) (∑ k, f (ε k) * β) μ := by
    rw [hlogΞ]
    refine HasDerivAt.fun_sum fun k _ => ?_
    rw [hf]
    have h1 : HasDerivAt (fun μ' => β * (μ' - ε k)) β μ := by
      simpa using ((hasDerivAt_id μ).sub_const (ε k)).const_mul β
    exact (hasDerivAt_softplus _).comp μ h1
  have hfderiv (x : ℝ) :
      HasDerivAt f (sigmoid (β * (μ - x)) * (1 - sigmoid (β * (μ - x))) * (-β)) x := by
    rw [show f = fun x => sigmoid (β * (μ - x)) from funext hf]
    have hin : HasDerivAt (fun x => β * (μ - x)) (-β) x := by
      simpa using ((hasDerivAt_id x).const_sub μ).const_mul β
    exact (hasDerivAt_sigmoid _).comp x hin
  refine ⟨hΞ μ, ⟨hPprod, hmarg⟩, ⟨hN, ?_, hE, fun k => ⟨?_, ?_⟩⟩, ⟨fun x => ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hderivΞ.deriv, ← Finset.sum_mul]
    field_simp
  · rw [hocc2, hocc]
    ring
  · rw [(hfderiv _).deriv, hf]
    field_simp
  · rw [hf]
    exact ⟨sigmoid_pos _, sigmoid_lt_one _⟩
  · rw [hf, sub_self, mul_zero, sigmoid_zero]
    norm_num
  · intro x y hxy
    rw [hf, hf]
    exact sigmoid_strictMono (by nlinarith)
  · intro x hx
    have h : Tendsto (fun b : ℝ => b * (μ - x)) atTop atTop :=
      tendsto_id.atTop_mul_const (sub_pos.2 hx)
    refine (tendsto_sigmoid_atTop.comp h).congr fun b => ?_
    rw [Function.comp_apply, one_div_exp_add_one_eq_sigmoid]
    ring_nf
  · intro x hx
    have h : Tendsto (fun b : ℝ => b * (μ - x)) atTop atBot :=
      tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hx)
    refine (tendsto_sigmoid_atBot.comp h).congr fun b => ?_
    rw [Function.comp_apply, one_div_exp_add_one_eq_sigmoid]
    ring_nf

end WantedExt.Physics
