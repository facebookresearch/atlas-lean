/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Schmidt-projection concentration of pure qubit pairs

A local measurement of total Hamming weight concentrates identical pairs into maximally entangled
branches, with an exact finite-block entropy balance.

## i. Overview

Choose the Schmidt bases so each pair has state $\sqrt{1-p}|00\rangle+\sqrt p|11\rangle$.
An $n$-bit word is represented by the subset of coordinates equal to one. The coefficient
matrix $C$ of a joint ket has Alice's word as its row and Bob's as its column; $CC^*$ is Alice's
reduced density. Measuring only the weight, not the word, retains the coherence between distinct
words of equal weight. Conditioned on a positive-probability outcome $k$, the residual ket
has $\binom nk$ equal Schmidt coefficients and hence $\log_2\binom nk$ bits of entanglement.

The mean log-rank equals $n h_2(p)-H(K)$ bits, where $K$ has the binomial outcome law.
The classical outcome costs at most $\log_2(n+1)$ bits, so the mean entanglement per input pair
tends to the binary entropy $h_2(p)$. This is the Schmidt-projection stage only. Its branch
log-rank is not a claim about an integer number of standard singlets at finite block length.

## ii. Key results

* `SchmidtConcentration.local_measurement` verifies orthogonal projectors, completeness, and
  identical local action on the input on either side.
* `SchmidtConcentration.outcome_probability` gives the binomial Born law, and
  `SchmidtConcentration.maximal_branch` computes the normalized ket and reduced density.
* `SchmidtConcentration.entanglement_balance` gives the exact mean log-rank and outcome entropy
  bounds. `SchmidtConcentration.yield_per_pair` gives the asymptotic rate, including endpoints.

## iii. Table of contents

* A. Weight classes and their entropy
* B. Local projection in the Schmidt basis
* C. Finite-block balance and asymptotic yield

## iv. References

C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial entanglement
by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1](https://arxiv.org/pdf/quant-ph/9511030v1), Sec. II, (5), p. 5,
(6) and the residual state, p. 6, and Sec. III, (8) and the entropy split, pp. 7–8.
The paper explicitly says that the measurement splits the initial entropy into outcome entropy
and residual entanglement. The result here covers the first stage, not subsequent standardization.
-/

@[expose] public section

noncomputable section

open Matrix Finset Complex InformationTheory Filter
open scoped Matrix BigOperators Topology ENNReal

namespace SchmidtConcentration

/-! ## A. Weight classes and their entropy -/

/-- Binary words, represented by the positions of their ones. -/
private abbrev W (n : ℕ) :=
  Finset (Fin n)

/-- Possible Hamming weights, including zero and the full block size. -/
private abbrev K (n : ℕ) :=
  Fin (n + 1)

/-- Weight of a physical word as a bounded outcome. -/
private def w {n : ℕ} (x : W n) : K n :=
  ⟨x.card, Nat.lt_succ_of_le (by simpa using x.card_le_univ)⟩

/-- Real indicator for a single weight class. -/
private def mask {n : ℕ} (k : K n) (x : W n) : ℝ :=
  if w x = k then 1 else 0

/-- Number of words of a specified weight, viewed as a real scalar. -/
private def size (n : ℕ) (k : K n) : ℝ :=
  n.choose k

/-- Probability of one particular binary word of a given weight. -/
private def B (p : ℝ) (n : ℕ) (k : K n) : ℝ :=
  p ^ k.val * (1 - p) ^ (n - k.val)

/-- Total probability assigned to one weight class. -/
private def prob (p : ℝ) (n : ℕ) (k : K n) :=
  size n k * B p n k

/-- Squared Schmidt coefficient on a matching pair of words. -/
private def mass (p : ℝ) {n : ℕ} (x : W n) :=
  B p n (w x)

private lemma count (n : ℕ) (k : K n) :
    (univ.filter fun x : W n ↦ w x = k).card = n.choose k := by
  have eq : (univ.filter fun x : W n ↦ w x = k) = univ.powersetCard k := by
    ext x
    simp [w, Fin.ext_iff]
  rw [eq, card_powersetCard]; simp

private lemma sizePos (n : ℕ) (k : K n) : 0 < size n k := by
  unfold size
  exact_mod_cast Nat.choose_pos (by omega : k.val ≤ n)

private lemma fiber {n : ℕ} (k : K n) (c : ℝ) :
    (∑ x : W n, if w x = k then c else 0) = size n k * c := by
  rw [← Finset.sum_filter, Finset.sum_const, count]; simp [size, nsmul_eq_mul]

private lemma group {n : ℕ} (f : K n → ℝ) :
    ∑ x : W n, f (w x) = ∑ k : K n, size n k * f k := by
  calc
    _ = ∑ x : W n, ∑ k : K n, if w x = k then f k else 0 := by simp
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun k _ ↦ fiber k (f k)

/-- Identify a set of occupied sites with its Boolean word. -/
private def bits (n : ℕ) : W n ≃ (Fin n → Bool)
    where
  toFun x i := decide (i ∈ x)
  invFun f := univ.filter (fun i ↦ f i = true)
  left_inv x := by ext i; simp
  right_inv f := by funext i; cases h : f i <;> simp [h]

/-- One-site probability in the Schmidt basis. -/
private def single (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- Independent product probability of a Boolean word. -/
private def weightFn (p : ℝ) {n : ℕ} (x : Fin n → Bool) :=
  ∏ i, single p (x i)

private lemma word_prod (p : ℝ) {n : ℕ} (x : W n) : weightFn p (bits n x) = mass p x := by
  unfold weightFn single; change (∏ i : Fin n, if decide (i ∈ x) then p else 1 - p) = _
  simp only [decide_eq_true_eq]; rw [Finset.prod_ite]
  have hh : (univ.filter fun i : Fin n ↦ i ∉ x) = xᶜ := by ext; simp
  simp [mass, B, w, hh, Finset.card_compl]

private lemma total_ent (p : ℝ) (n : ℕ) :
    (∑ x : Fin n → Bool, weightFn p x) = 1 ∧
      (∑ x : Fin n → Bool, Real.negMulLog (weightFn p x)) = n * Real.binEntropy p := by
  induction n with
  | zero => simp [weightFn]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)
    have wt (x : Bool × (Fin n → Bool)) :
      weightFn p (e x) = single p x.1 * weightFn p x.2 := by
      simp [weightFn, e, Fin.prod_univ_succ]
    constructor
    · rw [← Equiv.sum_comp e (weightFn p)]
      simp only [wt, Fintype.sum_prod_type, ← Finset.mul_sum, ih.1, mul_one]; simp [single]
    · rw [← Equiv.sum_comp e (fun x ↦ Real.negMulLog (weightFn p x))]
      simp only [wt, Fintype.sum_prod_type, Real.negMulLog_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, ih.1, ih.2, one_mul]
      simp [single, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; ring

private lemma words_total (p : ℝ) (n : ℕ) :
    (∑ x : W n, mass p x) = 1 ∧
      (∑ x : W n, Real.negMulLog (mass p x)) = n * Real.binEntropy p :=
  by
  obtain ⟨h, e⟩ := total_ent p n; rw [← Equiv.sum_comp (bits n) (weightFn p)] at h
  rw [← Equiv.sum_comp (bits n) (fun x ↦ Real.negMulLog (weightFn p x))] at e
  simpa only [word_prod] using And.intro h e

private lemma total (p : ℝ) (n : ℕ) : ∑ k : K n, prob p n k = 1 :=
  (group (B p n)).symm.trans (words_total p n).1

private lemma nn {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) (k : K n) : 0 ≤ B p n k :=
  mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

private lemma pnn {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) (k : K n) : 0 ≤ prob p n k :=
  mul_nonneg (sizePos n k).le (nn hp n k)

/-- **Law of the measured weight.** On the finite alphabet $0,\ldots,n$, give outcome $k$
the binomial mass $\binom nk p^k(1 - p)^{n-k}$ for $0\le p\le1$. The finite alphabet lets
one use the ordinary Shannon entropy in bits, with zero masses contributing zero.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, Sec. II, (5)–(6),
pp. 5–6](https://arxiv.org/pdf/quant-ph/9511030v1#page=6). -/
@[no_expose] def outcomeLaw (p : ℝ) (hp : p ∈ Set.Icc 0 1) (n : ℕ) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun k ↦ (ProbabilityTheory.binomial n ⟨p, hp⟩) {k.val}) (by
    have he (k : Fin (n + 1)) : (ProbabilityTheory.binomial n ⟨p, hp⟩) {k.val} =
        ENNReal.ofReal (prob p n k) := by
      rw [ProbabilityTheory.binomial_singleton]; congr 1; unfold prob size B; ring
    simp_rw [he]; rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ pnn hp n k), total]; simp)

private lemma lawval {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) (k : K n) :
    ((outcomeLaw p hp n) k).toReal = prob p n k := by
  change (ProbabilityTheory.binomial n ⟨p, hp⟩).real {k.val} = _
  rw [ProbabilityTheory.binomial_real_singleton]; unfold prob size B; ring

/-- **Mean entanglement after Schmidt projection.** Weight the branch entanglement
$\log_2\binom nk$ by its binomial probability and sum over $k$. For physical probabilities
this is the expected log-rank in bits, not the number of whole singlets directly obtained.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, Sec. III, (8), p. 8](https://arxiv.org/pdf/quant-ph/9511030v1#page=8).
The paper gives the mean log-rank in (8) and describes the entropy split immediately before it. -/
def meanLogRank (p : ℝ) (n : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), ((n.choose k : ℝ) * (p ^ k.val * (1 - p) ^ (n - k.val))) *
    Real.logb 2 (n.choose k)

private lemma yield_form (p : ℝ) (n : ℕ) :
    meanLogRank p n = ∑ k : K n, prob p n k * Real.logb 2 (size n k) := rfl

-- Group the entropy of the binary word by its weight. Equal masses within a class
-- give its conditional entropy as the logarithm of its cardinality.
private lemma chain {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) :
    meanLogRank p n =
      n * (Real.binEntropy p / Real.log 2) - shannonEntropy (outcomeLaw p hp n) := by
  have h := (group (fun k : K n ↦ Real.negMulLog (B p n k))).symm.trans (words_total p n).2
  have split (k : K n) :
    Real.negMulLog (prob p n k) + prob p n k * Real.log (size n k) =
      size n k * Real.negMulLog (B p n k) :=
    by rw [prob, Real.negMulLog_mul]; unfold Real.negMulLog; ring
  rw [yield_form]; unfold shannonEntropy; simp_rw [lawval hp, Real.logb, ← mul_div_assoc]
  rw [← Finset.sum_div]
  have h2 :
    (∑ k : K n, Real.negMulLog (prob p n k)) +
        (∑ k : K n, prob p n k * Real.log (size n k)) =
      n * Real.binEntropy p :=
    by rw [← Finset.sum_add_distrib]; simpa only [split] using h
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]; linarith

/-! ## B. Local projection in the Schmidt basis -/

/-- Bipartite coefficient matrix with one word-register label on each side. -/
private abbrev Mat (n : ℕ) :=
  Matrix (W n) (W n) ℂ

/-- Diagonal coefficient matrix for a real word-amplitude function. -/
private def D {ι : Type*} [DecidableEq ι] (f : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ (f i : ℂ)

private lemma Dmul {ι : Type*} [DecidableEq ι] [Fintype ι] (s t : ι → ℝ) :
    D s * D t = D (fun x ↦ s x * t x) := by simp [D, Matrix.diagonal_mul_diagonal]

private lemma Dstar {ι : Type*} [DecidableEq ι] (f : ι → ℝ) : (D f)ᴴ = D f := by
  simp [D, Matrix.diagonal_conjTranspose]

private lemma Dscale {ι : Type*} [DecidableEq ι] (a : ℝ) (f : ι → ℝ) :
    a • D f = D (fun i ↦ a * f i) := by
  ext i j
  by_cases h : i = j <;> simp [D, h, Complex.real_smul]

private lemma Dnorm {ι : Type*} [DecidableEq ι] [Fintype ι] (f : ι → ℝ) :
    (D f * (D f)ᴴ).trace.re = ∑ i, f i ^ 2 := by
  rw [Dstar, Dmul]
  simp [D, Matrix.trace_diagonal, pow_two]

/-- **Local Hamming-weight projector.** In the binary computational word basis, project
onto the span of words with exactly $k$ ones. A word is represented by its set of one positions.
The projector tests no individual bit and is independent of the Schmidt probability.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, Sec. II, (5), p. 5](https://arxiv.org/pdf/quant-ph/9511030v1#page=5). -/
def weightProjector (n : ℕ) (k : Fin (n + 1)) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  Matrix.diagonal fun x ↦ ((if x.card = k.val then (1 : ℝ) else 0) : ℂ)

private lemma proj_form (n : ℕ) (k : K n) : weightProjector n k = D (mask k) := by
  simp [weightProjector, D, mask, w, Fin.ext_iff, apply_ite Complex.ofReal]

/-- **Shared pure state in Schmidt coordinates.** For $n$ identical pairs and $0\le p\le1$,
the diagonal ket coefficient on a matching pair of words of weight $k$ is
$\sqrt{p^k(1 - p)^{n-k}}$. All nonmatching word pairs have zero amplitude.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, Sec. II, (5), p. 5](https://arxiv.org/pdf/quant-ph/9511030v1#page=5). -/
def inputState (n : ℕ) (p : ℝ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  Matrix.diagonal fun x ↦ (Real.sqrt (p ^ x.card * (1 - p) ^ (n - x.card)) : ℂ)

private lemma input_form (n : ℕ) (p : ℝ) : inputState n p = D (fun x ↦ Real.sqrt (mass p x)) :=
  rfl

/-- Unnormalized branch after multiplying by the local projector on Alice’s side. -/
private def projected (n : ℕ) (p : ℝ) (k : K n) :=
  weightProjector n k * inputState n p

/-- **Born probability of a local weight measurement.** For $0\le p\le1$, project the shared ket
on Alice's side and take its squared norm, $\operatorname{Tr}(CC^*)$ for the resulting unnormalized
coefficient matrix $C$. The binomial formula follows from this physical definition.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, Sec. II, (5)–(6),
pp. 5–6](https://arxiv.org/pdf/quant-ph/9511030v1#page=6). -/
def bornProbability (n : ℕ) (p : ℝ) (k : Fin (n + 1)) : ℝ :=
  let C := weightProjector n k * inputState n p
  (C * Cᴴ).trace.re

/-- Normalized coefficient matrix with equal amplitudes on the retained weight class. -/
private def uniform (n : ℕ) (k : K n) :=
  (Real.sqrt (size n k))⁻¹ • weightProjector n k

private lemma norm_state {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) :
    ((inputState n p) * (inputState n p)ᴴ).trace.re = 1 := by
  rw [input_form, Dnorm]
  simpa only [mass, Real.sq_sqrt (nn hp _ _)] using (words_total p n).1

private lemma sumP (n : ℕ) : (∑ k, weightProjector n k) = 1 := by
  ext x y
  by_cases h : x = y <;>
    simp [proj_form, D, mask, Matrix.sum_apply, Matrix.one_apply, h, apply_ite Complex.ofReal]

private lemma orth (n : ℕ) (k l : K n) :
    weightProjector n k * weightProjector n l = if k = l then weightProjector n k else 0 := by
  by_cases he : k = l
  · subst l; rw [ite_eq_left rfl]; simp only [proj_form]; rw [Dmul]; congr 1; funext x
    by_cases h : w x = k <;> simp [mask, h]
  · rw [ite_eq_right he]; simp only [proj_form]; rw [Dmul]; ext i j; by_cases g : i = j
    · subst j; by_cases h : w i = k <;> simp_all [D, mask, Ne.symm he]
    · simp [D, g]

private lemma other (n : ℕ) (p : ℝ) (k : K n) :
    projected n p k = inputState n p * (weightProjector n k)ᵀ := by
  unfold projected; simp only [proj_form, input_form]
  rw [show (D (mask k))ᵀ = D (mask k) from Matrix.diagonal_transpose _, Dmul, Dmul]
  congr 1; funext; ring

private lemma entryP (n : ℕ) (p : ℝ) (k : K n) :
    projected n p k = Real.sqrt (B p n k) • weightProjector n k := by
  unfold projected; simp only [proj_form, input_form]
  rw [Dmul, Dscale]; congr 1; funext x; by_cases h : w x = k <;> simp [mask, mass, h]

private lemma probability {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) (k : K n) :
    bornProbability n p k = prob p n k := by
  change ((projected n p k) * (projected n p k)ᴴ).trace.re = _
  rw [entryP]; simp only [proj_form]; rw [Dscale, Dnorm]
  have hx (x : W n) :
    (Real.sqrt (B p n k) * mask k x) ^ 2 = if w x = k then B p n k else 0 := by
    by_cases h : w x = k <;> simp [mask, h, Real.sq_sqrt (nn hp _ _)]
  simp_rw [hx]; exact fiber ..

private lemma uniformRed (n : ℕ) (k : K n) :
    uniform n k * (uniform n k)ᴴ = (size n k)⁻¹ • weightProjector n k := by
  unfold uniform; simp only [proj_form]; rw [Dscale, Dstar, Dmul, Dscale]; congr 1; funext x
  by_cases h : w x = k
  · simp only [mask, ite_eq_left h, mul_one]
    rw [← mul_inv, Real.mul_self_sqrt (sizePos _ _).le]
  · simp [mask, h]

private lemma uniformNorm (n : ℕ) (k : K n) : (uniform n k * (uniform n k)ᴴ).trace = 1 := by
  rw [uniformRed, proj_form, Dscale]; simp only [D, Matrix.trace_diagonal, ← Complex.ofReal_sum]
  change ((∑ i : W n, (size n k)⁻¹ * mask k i : ℝ) : ℂ) = ((1 : ℝ) : ℂ)
  apply congrArg Complex.ofReal; rw [← Finset.mul_sum]; unfold mask
  rw [fiber, mul_one, inv_mul_cancel₀ (sizePos _ _).ne']

private lemma normalized {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) (k : K n)
    (h : 0 < bornProbability n p k) :
    (Real.sqrt (bornProbability n p k))⁻¹ • projected n p k = uniform n k := by
  rw [probability hp, prob] at h ⊢
  rw [entryP, smul_smul, uniform]; congr 1; rw [Real.sqrt_mul (sizePos _ _).le, mul_inv]
  field_simp [(Real.sqrt_pos.2 (pos_of_mul_pos_right h (sizePos n k).le)).ne']

private lemma copies_entry {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) (x y : W n) :
    inputState n p x y =
      ∏ i : Fin n,
        (if (i ∈ x ↔ i ∈ y) then (Real.sqrt (if i ∈ x then p else 1 - p) : ℂ) else 0) := by
  by_cases h : x = y
  · subst y
    simp only [input_form, D, Matrix.diagonal_apply_eq, iff_self, ite_true,
      ← Complex.ofReal_prod]
    rw [← word_prod, weightFn,
      Real.sqrt_prod _
        (fun i _ ↦ by
          unfold single
          split <;>
            first
            | exact hp.1
            | exact sub_nonneg.mpr hp.2)]
    simp [single, bits]
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ x ↔ i ∈ y) := by by_contra! hh; exact h (Finset.ext hh)
    rw [show inputState n p x y = 0 by simp [input_form, D, h]]; symm
    exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)

private lemma bin_law {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) (k : K n) :
    bornProbability n p k = (ProbabilityTheory.binomial n ⟨p, hp⟩).real { k.val } := by
  rw [probability hp, ProbabilityTheory.binomial_real_singleton]; unfold prob size B; ring

/-! ## C. Finite-block balance and asymptotic yield -/

private lemma entropy_bounds {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) :
    0 ≤ shannonEntropy (outcomeLaw p hp n) ∧
      shannonEntropy (outcomeLaw p hp n) ≤ Real.logb 2 (n + 1) :=
  ⟨shannonEntropy_nonneg _, by simpa using shannonEntropy_le_logb_card (outcomeLaw p hp n)⟩

private lemma loglim : Tendsto (fun n : ℕ ↦ Real.logb 2 (n + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by linarith : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) + 1)
      tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have h2 : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / n) atTop (𝓝 1) := by
    simpa using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  have h := (h1.mul h2).div_const (Real.log 2); simp only [zero_mul, zero_div] at h
  apply h.congr'; filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change _ = Real.logb 2 _ / _; rw [Real.logb]; field_simp

private lemma rate {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Tendsto (fun n : ℕ ↦ meanLogRank p n / n) atTop (𝓝 (Real.binEntropy p / Real.log 2)) := by
  have h : Tendsto (fun n : ℕ ↦ shannonEntropy (outcomeLaw p hp n) / (n : ℝ)) atTop (𝓝 0) := by
    apply
      squeeze_zero (fun n ↦ div_nonneg (entropy_bounds hp n).1 (Nat.cast_nonneg _))
        (fun n ↦ div_le_div_of_nonneg_right (entropy_bounds hp n).2 (Nat.cast_nonneg _))
        loglim
  have h' := (tendsto_const_nhds (x := Real.binEntropy p / Real.log 2)).sub h
  rw [sub_zero] at h'; apply h'.congr'; filter_upwards [eventually_ge_atTop 1] with n hn
  rw [chain hp, sub_div,
    mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega))]

/-- **Tensor product of the original pure pairs.** The squared Schmidt coefficients are
$1-p,p$. Each input amplitude is the product of $n$ one-pair coefficients: a site contributes
zero for unequal bits, $\sqrt{1-p}$ for two zeros and $\sqrt p$ for two ones. The squared norm
of the full ket, the trace of Alice's reduced density matrix, is one.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, Sec. II, (5), p. 5](https://arxiv.org/pdf/quant-ph/9511030v1#page=5). -/
theorem input_pairs {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) :
    ((inputState n p) * (inputState n p)ᴴ).trace.re = 1 ∧
      ∀ x y : Finset (Fin n), inputState n p x y = ∏ i : Fin n,
        if (i ∈ x ↔ i ∈ y) then (Real.sqrt (if i ∈ x then p else 1 - p) : ℂ) else 0 :=
  ⟨norm_state hp n, copies_entry hp n⟩

/-- **Complete local Schmidt projection.** The weight projectors are self-adjoint, have
pairwise zero products for different weights, square to themselves, and sum to the identity.
On the shared input their action from Alice's side agrees with the transposed action from Bob's
side. Measuring the weight does not distinguish different words of the same weight.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, Sec. II, (5), p. 5](https://arxiv.org/pdf/quant-ph/9511030v1#page=5). -/
theorem local_measurement (n : ℕ) (p : ℝ) :
    (∑ k, weightProjector n k) = 1 ∧
    (∀ k, (weightProjector n k)ᴴ = weightProjector n k) ∧
    (∀ k l, weightProjector n k * weightProjector n l =
      if k = l then weightProjector n k else 0) ∧
    ∀ k, weightProjector n k * inputState n p = inputState n p * (weightProjector n k)ᵀ :=
  ⟨sumP n, fun k ↦ by rw [proj_form, Dstar], orth n, other n p⟩

/-- **Binomial probability of a weight outcome.** The squared norm of the unnormalized
projected ket for outcome $k$ is $\binom nk p^k(1 - p)^{n-k}$, the binomial point mass.
This includes deterministic probabilities $p=0,1$ and the empty block. The law is on
$0,\ldots,n$ and its Shannon entropy is measured in bits.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, Sec. II, (5)–(6),
pp. 5–6](https://arxiv.org/pdf/quant-ph/9511030v1#page=6). -/
theorem outcome_probability {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) (k : Fin (n + 1)) :
    bornProbability n p k = (n.choose k : ℝ) * p ^ k.val * (1 - p) ^ (n - k.val) ∧
    bornProbability n p k = (ProbabilityTheory.binomial n ⟨p, hp⟩).real {k.val} ∧
    ((outcomeLaw p hp n) k).toReal = bornProbability n p k := by
  exact ⟨(probability hp n k).trans (by unfold prob size B; ring), bin_law hp n k,
    (lawval hp n k).trans (probability hp n k).symm⟩

/-- **Conditional maximally entangled branch.** For a positive-probability weight $k$, divide
the projected coefficient matrix by the square root of its Born probability. The result is the
uniform superposition of $|x,x\rangle$ over the weight-$k$ words. Its reduced density is
$\Pi_k/\binom nk$, the normalized identity on that support, and has trace one. There are
exactly $\binom nk$ such words, so this is the Schmidt rank, not the dimension $2^n$ of the
whole local register. No conditional state is asserted for an impossible outcome.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, Sec. II, (5)–(6),
pp. 5–6](https://arxiv.org/pdf/quant-ph/9511030v1#page=6). -/
theorem maximal_branch {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) (k : Fin (n + 1))
    (h : 0 < bornProbability n p k) :
    let C := (Real.sqrt (bornProbability n p k))⁻¹ • (weightProjector n k * inputState n p)
    C = (Real.sqrt (n.choose k : ℝ))⁻¹ • weightProjector n k ∧
      C * Cᴴ = (n.choose k : ℝ)⁻¹ • weightProjector n k ∧ (C * Cᴴ).trace = 1 ∧
      (univ.filter fun x : Finset (Fin n) ↦ x.card = k.val).card = n.choose k := by
  intro C
  have hc : C = uniform n k := normalized hp n k h
  rw [hc]; exact ⟨rfl, uniformRed n k, uniformNorm n k, by simp⟩

/-- **Exact entropy balance in bits.** Let $K$ have the binomial weight law of $n$ identical
pairs with a squared Schmidt coefficient $p$. Its entropy is between zero and $\log_2(n+1)$,
and the mean entanglement remaining after projection is $n h_2(p)-H(K)$ bits. Here $h_2$ is
the Shannon entropy of a single Bernoulli bit, not a Rényi entropy. The formula includes
$p=0,1$, when the expected entanglement and outcome entropy both vanish.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, Sec. III, (8), p. 8](https://arxiv.org/pdf/quant-ph/9511030v1#page=8).
Equation (8) gives the mean log-rank. The preceding paragraph describes the exact entropy split;
the following paragraph gives logarithmic growth of the outcome entropy. The bound
$H(K)\le\log_2(n+1)$ follows here from the $n+1$ possible outcomes. -/
theorem entanglement_balance {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) :
    meanLogRank p n = n * (Real.binEntropy p / Real.log 2) - shannonEntropy (outcomeLaw p hp n) ∧
      0 ≤ shannonEntropy (outcomeLaw p hp n) ∧
      shannonEntropy (outcomeLaw p hp n) ≤ Real.logb 2 (n + 1) :=
  ⟨chain hp n, entropy_bounds hp n⟩

/-- **Asymptotic entanglement per input pair.** As the number of copies tends to infinity,
the mean log-rank of the normalized Schmidt-projection branches divided by $n$ tends to the
single-pair binary entropy in bits, including zero at the two deterministic endpoints. This
is a first-stage entanglement yield, without the subsequent conversion to integer singlets.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, Sec. III, (8), p. 8](https://arxiv.org/pdf/quant-ph/9511030v1#page=8).
The paper gives the mean log-rank in (8) and describes the entropy split immediately before it. -/
theorem yield_per_pair {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Tendsto (fun n : ℕ ↦ meanLogRank p n / n) atTop (𝓝 (Real.binEntropy p / Real.log 2)) :=
  rate hp

/-- **Zero yield for unentangled inputs.** If the squared Schmidt coefficient is zero or one,
the outcome is deterministic and no entanglement is concentrated: both the mean log-rank and
the Shannon entropy of the outcome law vanish for every block size.

Source: C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial
entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052,
[DOI](https://doi.org/10.1103/PhysRevA.53.2046), read in
[arXiv:quant-ph/9511030v1, (6), p. 6;
(8), p. 8](https://arxiv.org/pdf/quant-ph/9511030v1#page=8).
The endpoint equalities are proved here. -/
lemma deterministic_yield {p : ℝ} (hp : p ∈ Set.Icc 0 1) (he : p = 0 ∨ p = 1) (n : ℕ) :
    meanLogRank p n = 0 ∧ shannonEntropy (outcomeLaw p hp n) = 0 := by
  obtain ⟨h, hn, _⟩ := entanglement_balance hp n
  have hy : 0 ≤ meanLogRank p n := by
    rw [yield_form]; apply Finset.sum_nonneg; intro k _
    exact mul_nonneg (pnn hp n k) (Real.logb_nonneg one_lt_two
      (by unfold size; exact_mod_cast Nat.one_le_iff_ne_zero.mpr
            (Nat.choose_pos (by omega : k.val ≤ n)).ne'))
  have hz : Real.binEntropy p = 0 := Real.binEntropy_eq_zero.mpr he
  rw [hz, zero_div, mul_zero, zero_sub] at h
  exact ⟨by linarith, by linarith⟩

end SchmidtConcentration
