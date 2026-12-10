/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalMutualInformation

/-!
# Transfer entropy

For processes `(I_n)` and `(J_n)` with values in finite types and a history length (Markov order)
`k`, write `i^{(k)}_n = (i_n, …, i_{n-k+1})`, as the function `Fin k → α` with `m ↦ i_{n-m}`, and
`j^{(k)}_n` likewise. The transfer entropy from `J` to `I` is a function of the joint law `p` of
`(i_{n+1}, i^{(k)}_n, j^{(k)}_n)`, the same at every time `n` for jointly stationary processes:
`TE_{J→I}(p) = ∑ p(a, x, y) log₂ (p(a | x, y) / p(a | x))`. It is the mean Kullback–Leibler
divergence of `p(· | x)` from `p(· | x, y)` and the conditional mutual information
`I(I_{n+1}; J^{(k)}_n | I^{(k)}_n)`; it is nonnegative, and zero exactly when `i_{n+1}` and
`j^{(k)}_n` are conditionally independent given `i^{(k)}_n`. For two binary processes it can be
one bit in one direction and zero in the other while the processes are uncorrelated at the two
times involved and the past of `J` does not improve the best affine prediction of `I`.

## Main definitions

* `InformationTheory.transferEntropy`: the transfer entropy, in bits.

## Main results

* `InformationTheory.transferEntropy_eq_cmi`:
  **Transfer entropy is a conditional mutual information**.
* `InformationTheory.exists_transferEntropy_directed_nonlinear`:
  **Transfer entropy is directed and detects non-linear coupling**.

## Implementation notes

The logarithm is in base two, as in `finiteConditionalMutualInformation`; the sources leave its
base open. A history is a function `Fin k → α`, and the definition takes any `k`.

## References

* T. Schreiber, "Measuring information transfer", Phys. Rev. Lett. 85 (2000) 461–464, in the
  numbering of arXiv:nlin/0001042v1 (the version read): Eqs. (1) and (4).
* O. Stetter, D. Battaglia, J. Soriano and T. Geisel, "Model-free reconstruction of excitatory
  neuronal connectivity from calcium imaging signals", PLoS Comput. Biol. 8 (2012) e1002653:
  Materials and Methods, "Generalized Transfer Entropy", Eq. (9).
-/

@[expose] public section

namespace InformationTheory

open Real
open scoped ENNReal NNReal

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A pushforward along an injective map, at an image point. -/
private theorem map_apply_of_injective {δ ε : Type*} (r : PMF δ) {g : δ → ε}
    (hg : Function.Injective g) (z : δ) : (r.map g) (g z) = r z := by
  rw [PMF.map_apply, tsum_eq_single z fun a ha ↦ by simp [(hg.ne ha).symm]]
  simp

/-- **Transfer entropy.** Let `α` and `β` be finite types, `k` a natural number, and `p` a
probability mass function on `α × (Fin k → α) × (Fin k → β)`, with marginals `p(x, y)`,
`p(a, x)` and `p(x)`, and with `p(a | x, y) = p(a, x, y) / p(x, y)` and `p(a | x) = p(a, x) / p(x)`.
Then, in bits,

`transferEntropy p = ∑_{a, x, y} p(a, x, y) log₂ (p(a | x, y) / p(a | x))`.

A term with `p(a, x, y) = 0` is `0`.

Source: introduced here, for the transfer entropy of T. Schreiber, Phys. Rev. Lett. 85 (2000)
461–464 (Eq. (4) in the numbering of arXiv:nlin/0001042v1, the version read) and of O. Stetter,
D. Battaglia, J. Soriano and T. Geisel,
PLoS Comput. Biol. 8 (2012) e1002653 (Materials and Methods, Eq. (9)), which is stated there for
two discrete processes `I` and `J`, of Markov order `k` in Stetter et al. and approximated by
stationary Markov processes of order `k` in Schreiber (whose source history has a length `l`),
with `p` the joint law of `(i_{n+1}, i^{(k)}_n, j^{(k)}_n)`, a history `x` listing `x m = i_{n-m}`,
as the transfer entropy from `J` to `I`. -/
noncomputable def transferEntropy {k : ℕ} (p : PMF (α × (Fin k → α) × (Fin k → β))) : ℝ :=
  ∑ t, (p t).toReal * logb 2 ((p t).toReal / ((p.map fun s ↦ s.2) t.2).toReal /
    (((p.map fun s ↦ (s.1, s.2.1)) (t.1, t.2.1)).toReal / ((p.map fun s ↦ s.2.1) t.2.1).toReal))

/-- **Transfer entropy is a conditional mutual information.** Let `α` and `β` be finite types and
`p` a probability mass function on `α × (Fin k → α) × (Fin k → β)`, the joint law of
`(i_{n+1}, i^{(k)}_n, j^{(k)}_n)`, with `p(x, y)`, `p(a, x)`, `p(x)`, `p(a | x, y)` and
`p(a | x)` as in `transferEntropy`. Then:

1. `TE_{J→I}(p) = ∑_{x, y} p(x, y) ∑_a p(a | x, y) log₂ (p(a | x, y) / p(a | x))`, the mean over
   `(x, y)` of the Kullback–Leibler divergence, in bits, of `p(· | x)` from `p(· | x, y)`;
2. `TE_{J→I}(p) = I(I_{n+1}; J^{(k)}_n | I^{(k)}_n)`, the `finiteConditionalMutualInformation` of
   the law of `(i_{n+1}, j^{(k)}_n, i^{(k)}_n)`;
3. `0 ≤ TE_{J→I}(p)`;
4. `TE_{J→I}(p) = 0` if and only if `p(a, x, y) p(x) = p(a, x) p(x, y)` for all `a`, `x` and
   `y`: `i_{n+1}` and `j^{(k)}_n` are conditionally independent given `i^{(k)}_n`.

Source: O. Stetter, D. Battaglia, J. Soriano and T. Geisel, PLoS Comput. Biol. 8 (2012)
e1002653, Materials and Methods, "Generalized Transfer Entropy", the text after Eq. (9), for
items 1, 3 and 4; T. Schreiber, Phys. Rev. Lett. 85 (2000) 461–464, in the numbering of
arXiv:nlin/0001042v1 (the version read), Eqs. (1) and (4), for item 1. Derived here: item 2, and
items 3 and 4 from it through `finiteConditionalMutualInformation_nonneg` and
`finiteConditionalMutualInformation_eq_zero_iff`. -/
theorem transferEntropy_eq_cmi {k : ℕ} (p : PMF (α × (Fin k → α) × (Fin k → β))) :
    transferEntropy p = ∑ x, ∑ y, ((p.map fun t ↦ t.2) (x, y)).toReal *
      ∑ a, (p (a, x, y)).toReal / ((p.map fun t ↦ t.2) (x, y)).toReal *
        logb 2 ((p (a, x, y)).toReal / ((p.map fun t ↦ t.2) (x, y)).toReal /
          (((p.map fun t ↦ (t.1, t.2.1)) (a, x)).toReal / ((p.map fun t ↦ t.2.1) x).toReal)) ∧
    transferEntropy p = finiteConditionalMutualInformation (p.map fun t ↦ (t.1, t.2.2, t.2.1)) ∧
    0 ≤ transferEntropy p ∧
    (transferEntropy p = 0 ↔ ∀ a x y, p (a, x, y) * (p.map fun t ↦ t.2.1) x =
      (p.map fun t ↦ (t.1, t.2.1)) (a, x) * (p.map fun t ↦ t.2) (x, y)) := by
  set q := p.map fun t ↦ (t.1, t.2.2, t.2.1)
  have hσ : Function.Injective fun t : α × (Fin k → α) × (Fin k → β) ↦ (t.1, t.2.2, t.2.1) := by
    rintro ⟨a, x, y⟩ ⟨a', x', y'⟩ h
    simp_all [Prod.ext_iff]
  have hq : ∀ a x y, q (a, y, x) = p (a, x, y) := fun a x y ↦ map_apply_of_injective p hσ (a, x, y)
  have hZ : (q.map fun t ↦ t.2.2) = p.map fun t ↦ t.2.1 := by rw [PMF.map_comp]; rfl
  have hXZ : (q.map fun t ↦ (t.1, t.2.2)) = p.map fun t ↦ (t.1, t.2.1) := by rw [PMF.map_comp]; rfl
  have hYZ : ∀ x y, (q.map fun t ↦ t.2) (y, x) = (p.map fun t ↦ t.2) (x, y) := fun x y ↦ by
    rw [PMF.map_comp, show ((fun t ↦ t.2) ∘ fun t : α × (Fin k → α) × (Fin k → β) ↦
      (t.1, t.2.2, t.2.1)) = Prod.swap ∘ fun t ↦ t.2 from rfl, ← PMF.map_comp]
    exact map_apply_of_injective _ Prod.swap_injective (x, y)
  have hcmi : transferEntropy p = finiteConditionalMutualInformation q := by
    rw [finiteConditionalMutualInformation, transferEntropy, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only
    rw [hq, hZ, hXZ, hYZ]
    congr 2
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  refine ⟨?_, hcmi, hcmi ▸ finiteConditionalMutualInformation_nonneg q, ?_⟩
  · rw [transferEntropy, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only
    by_cases h0 : ((p.map fun t ↦ t.2) (x, y)).toReal = 0
    · have hle := toReal_le_map_apply p (fun t ↦ t.2) (a, x, y)
      have : (p (a, x, y)).toReal = 0 := le_antisymm (h0 ▸ hle) ENNReal.toReal_nonneg
      simp [this]
    · rw [← mul_assoc, mul_div_cancel₀ _ h0]
  · rw [hcmi, finiteConditionalMutualInformation_eq_zero_iff, forall_congr' fun a ↦ forall_comm]
    refine forall_congr' fun a ↦ forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
    rw [hq, hZ, hXZ, hYZ]

/-! ### An example: directed and non-linear coupling of two binary processes -/

/-- Three fair bits. -/
private noncomputable def bits : PMF (Bool × Bool × Bool) :=
  PMF.ofFintype (fun _ ↦ ((1 / 8 : ℝ≥0) : ℝ≥0∞)) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num
    rw [show (8 : ℝ≥0∞) = 8 by rfl, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

/-- The window of the example: three fair bits `(b₀, b₁, b₂)` give `i_n = b₀`, `j_n = b₀ xor b₁`,
`i_{n+1} = b₁` and `j_{n+1} = b₁ xor b₂`. -/
private noncomputable def xorWindow : PMF (Fin 2 → Bool × Bool) :=
  bits.map fun b ↦ ![(b.1, xor b.1 b.2.1), (b.2.1, xor b.2.1 b.2.2)]

/-- Masses of an image of three fair bits. -/
private theorem toReal_map_bits {δ : Type*} [DecidableEq δ] (f : Bool × Bool × Bool → δ) (d : δ) :
    ((bits.map f) d).toReal = ∑ b, if f b = d then (1 / 8 : ℝ) else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun b _ ↦ by
    split_ifs <;> simp [PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : f b = d
  · simp [h, bits]
  · simp [h, Ne.symm h]

/-- Means under `xorWindow`, as averages over three fair bits. -/
private theorem sum_xorWindow (φ : (Fin 2 → Bool × Bool) → ℝ) :
    ∑ x, (xorWindow x).toReal * φ x =
      ∑ b : Bool × Bool × Bool,
        (1 / 8 : ℝ) * φ ![(b.1, xor b.1 b.2.1), (b.2.1, xor b.2.1 b.2.2)] := by
  rw [xorWindow, ← sum_toReal_mul_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [bits]

private theorem negMulLog_half : negMulLog (1 / 2) = log 2 / 2 := by
  rw [negMulLog, one_div, log_inv]
  ring

private theorem negMulLog_quarter : negMulLog (1 / 4) = log 2 / 2 := by
  rw [negMulLog, show (4 : ℝ) = 2 ^ 2 by norm_num, one_div, log_inv, log_pow]
  ring

private theorem negMulLog_eighth : negMulLog (1 / 8) = 3 * log 2 / 8 := by
  rw [negMulLog, show (8 : ℝ) = 2 ^ 3 by norm_num, one_div, log_inv, log_pow]
  ring

/-! Constant histories of length one carry the entropy of their value. -/

private theorem shannonEntropy_map_const_one {τ δ : Type*} [Fintype δ] (p : PMF τ) (g : τ → δ) :
    shannonEntropy (p.map fun b ↦ fun _ : Fin 1 ↦ g b) = shannonEntropy (p.map g) := by
  rw [show (fun b ↦ fun _ : Fin 1 ↦ g b) = Function.const (Fin 1) ∘ g from rfl, ← PMF.map_comp,
    shannonEntropy_map_of_injective _ _ Function.const_injective]

private theorem shannonEntropy_map_snd_const {τ δ ε : Type*} [Fintype δ] [Fintype ε] (p : PMF τ)
    (g : τ → δ) (h : τ → ε) :
    shannonEntropy (p.map fun b ↦ (g b, fun _ : Fin 1 ↦ h b)) =
      shannonEntropy (p.map fun b ↦ (g b, h b)) := by
  rw [show (fun b ↦ (g b, fun _ : Fin 1 ↦ h b)) =
    Prod.map id (Function.const (Fin 1)) ∘ fun b ↦ (g b, h b) from rfl, ← PMF.map_comp,
    shannonEntropy_map_of_injective _ _ (Function.injective_id.prodMap Function.const_injective)]

private theorem shannonEntropy_map_fst_const {τ δ ε : Type*} [Fintype δ] [Fintype ε] (p : PMF τ)
    (g : τ → δ) (h : τ → ε) :
    shannonEntropy (p.map fun b ↦ ((fun _ : Fin 1 ↦ g b), h b)) =
      shannonEntropy (p.map fun b ↦ (g b, h b)) := by
  rw [show (fun b ↦ ((fun _ : Fin 1 ↦ g b), h b)) =
    Prod.map (Function.const (Fin 1)) id ∘ fun b ↦ (g b, h b) from rfl, ← PMF.map_comp,
    shannonEntropy_map_of_injective _ _ (Function.const_injective.prodMap Function.injective_id)]

private theorem shannonEntropy_map_snd_const_const {τ γ δ ε : Type*} [Fintype γ] [Fintype δ]
    [Fintype ε] (p : PMF τ) (f : τ → γ) (g : τ → δ) (h : τ → ε) :
    shannonEntropy (p.map fun b ↦ (f b, (fun _ : Fin 1 ↦ g b), fun _ : Fin 1 ↦ h b)) =
      shannonEntropy (p.map fun b ↦ (f b, g b, h b)) := by
  rw [show (fun b ↦ (f b, (fun _ : Fin 1 ↦ g b), fun _ : Fin 1 ↦ h b)) =
    Prod.map id (Prod.map (Function.const (Fin 1)) (Function.const (Fin 1))) ∘
      fun b ↦ (f b, g b, h b) from rfl, ← PMF.map_comp,
    shannonEntropy_map_of_injective _ _ (Function.injective_id.prodMap
      (Function.const_injective.prodMap Function.const_injective))]

/-- **Transfer entropy is directed and detects non-linear coupling.** There is a probability mass
function `w` on `Fin 2 → Bool × Bool`, the joint law of the values `(i_n, j_n)` and
`(i_{n+1}, j_{n+1})` of two binary processes at the times `0 = n` and `1 = n + 1`, with the same
law at both times, such that, for histories of length `1` and the values `false = 0` and
`true = 1`:

1. `TE_{J→I} = 1` and `TE_{I→J} = 0`, the `transferEntropy` of the laws of `(i_{n+1}, i_n, j_n)`
   and of `(j_{n+1}, j_n, i_n)`;
2. `i_u` and `j_v` are uncorrelated for all `u` and `v` in `{0, 1}`;
3. some affine predictor `a₀ + b₀ i_n` of `i_{n+1}` has a mean squared error at most that of
   every affine predictor `a + b i_n + c j_n`; equivalently, the least mean squared errors of
   affine prediction of `i_{n+1}` from `i_n` and from `(i_n, j_n)` agree, which linear Granger
   causality from `J` to `I` compares.

The proof takes for `w` the two-time window of the jointly stationary processes `i_t = b_t` and
`j_t = b_t xor b_{t+1}` for independent fair bits `b_t`.

Source: derived here, with `w` the law of `i_n = b₀`, `j_n = b₀ xor b₁`, `i_{n+1} = b₁` and
`j_{n+1} = b₁ xor b₂` for three fair bits `b₀`, `b₁`, `b₂`, so that `i_{n+1} = i_n xor j_n`.
T. Schreiber, Phys. Rev. Lett. 85 (2000) 461–464 (in the numbering of arXiv:nlin/0001042v1, the
version read), notes after Eq. (4) that
the transfer entropy is not symmetric, and O. Stetter, D. Battaglia, J. Soriano and T. Geisel,
PLoS Comput. Biol. 8 (2012) e1002653 (Abstract and Figure 6) contrast it, as a non-linear measure,
with cross-correlation and Granger causality. -/
theorem exists_transferEntropy_directed_nonlinear :
    ∃ w : PMF (Fin 2 → Bool × Bool), w.map (· 0) = w.map (· 1) ∧
      transferEntropy (w.map fun x ↦ ((x 1).1, fun _ : Fin 1 ↦ (x 0).1, fun _ : Fin 1 ↦ (x 0).2)) =
        1 ∧
      transferEntropy (w.map fun x ↦ ((x 1).2, fun _ : Fin 1 ↦ (x 0).2, fun _ : Fin 1 ↦ (x 0).1)) =
        0 ∧
      (∀ u v : Fin 2, ∑ x, (w x).toReal * ((x u).1.toNat * (x v).2.toNat) =
        (∑ x, (w x).toReal * (x u).1.toNat) * ∑ x, (w x).toReal * (x v).2.toNat) ∧
      ∃ a₀ b₀ : ℝ, ∀ a b c : ℝ,
        ∑ x, (w x).toReal * ((x 1).1.toNat - a₀ - b₀ * (x 0).1.toNat) ^ 2 ≤
          ∑ x, (w x).toReal * ((x 1).1.toNat - a - b * (x 0).1.toNat - c * (x 0).2.toNat) ^ 2 := by
  refine ⟨xorWindow, ?_, ?_, ?_, ?_, 1 / 2, 0, fun a b c ↦ ?_⟩
  · simp only [xorWindow, PMF.map_comp]
    ext d
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      toReal_map_bits, toReal_map_bits]
    rcases d with ⟨d₁, d₂⟩
    cases d₁ <;> cases d₂ <;> simp [Fintype.sum_prod_type] <;> ring
  · rw [(transferEntropy_eq_cmi _).2.1, finiteConditionalMutualInformation_eq]
    simp only [xorWindow, PMF.map_comp, Function.comp_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, shannonEntropy_map_const_one, shannonEntropy_map_snd_const,
      shannonEntropy_map_fst_const, shannonEntropy_map_snd_const_const]
    simp only [shannonEntropy, toReal_map_bits, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [negMulLog_half, negMulLog_quarter]
    field_simp
    ring
  · rw [(transferEntropy_eq_cmi _).2.1, finiteConditionalMutualInformation_eq]
    simp only [xorWindow, PMF.map_comp, Function.comp_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, shannonEntropy_map_const_one, shannonEntropy_map_snd_const,
      shannonEntropy_map_fst_const, shannonEntropy_map_snd_const_const]
    simp only [shannonEntropy, toReal_map_bits, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [negMulLog_half, negMulLog_quarter, negMulLog_eighth]
    field_simp
    ring
  · intro u v
    simp only [sum_xorWindow]
    fin_cases u <;> fin_cases v <;> simp [Fintype.sum_prod_type] <;> norm_num
  · simp only [sum_xorWindow]
    simp [Fintype.sum_prod_type]
    nlinarith [sq_nonneg (1 / 2 - a - b / 2 - c / 2), sq_nonneg b, sq_nonneg c]

end InformationTheory
