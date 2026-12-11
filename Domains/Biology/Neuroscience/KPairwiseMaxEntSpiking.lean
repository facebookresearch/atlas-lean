/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Pairwise and K-pairwise laws for spiking patterns

A pattern is the set of cells firing in one bin. We use indicators `xᵢ ∈ {0,1}`, rather
than the spins `sᵢ = 2xᵢ − 1` of Tkačik et al. In these coordinates the spin sum is `2K − n`;
its potential is reindexed, fields and couplings are reparameterized, and an additive constant
in the energy cancels in the normalized law. Each unordered pair is counted once.

The entropy results allow competitors with zero masses. Full-support feasible moments admit a
finite Gibbs fit; matching the moments is equivalent to maximizing the mean log-likelihood.
Identifiability of parameters requires independence of the statistics modulo constants.
-/

@[expose] public section

namespace NeuralSpiking

open Finset

/-- For a population of `n` cells, a binary spike pattern is the subset of `Fin n` that fires
in one time bin. The empty subset is silence, also when `n = 0`.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, introduction to Eq. (1);
https://doi.org/10.1371/journal.pcbi.1003408. -/
abbrev Pattern (n : ℕ) := Finset (Fin n)

/-- Pairs of distinct cells in a population of size `n` are indexed once each by `(i,j)` with
`i < j`. There are no diagonal terms or independent reversed couplings.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eq. (19), with symmetric
couplings summed once per unordered pair; https://doi.org/10.1371/journal.pcbi.1003408. -/
abbrev CellPair (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

variable {n : ℕ}

/-- For a pattern `s` of `n` cells, its population spike count is its cardinality, an integer
from zero through `n` inclusive.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (14)–(17),
with the spin sum recoded as `2K − n`; https://doi.org/10.1371/journal.pcbi.1003408. -/
def spikeCount (s : Pattern n) : Fin (n + 1) :=
  ⟨s.card, Nat.lt_succ_of_le (by simpa using s.card_le_univ)⟩

/-- For real fields `h`, real unordered-pair couplings `J`, and active set `s` in a population
of `n` cells, the pairwise score is the sum of `hᵢ` over firing cells plus the sum of `Jᵢⱼ`
over pairs `i < j` whose cells both fire. The score is minus the pairwise energy.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eq. (19), in spike-indicator
coordinates; https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def pairwiseScore (h : Fin n → ℝ) (J : CellPair n → ℝ) (s : Pattern n) : ℝ :=
  (∑ i ∈ s, h i) + ∑ e : CellPair n, if e.val.1 ∈ s ∧ e.val.2 ∈ s then J e else 0

/-- For real fields `h`, unordered-pair couplings `J`, and a real potential `V` on counts
`0,…,n`, the energy of an active set `s` is minus the pairwise score minus `V(|s|)`.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eq. (20), in spike-indicator
coordinates; https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def energy (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (s : Pattern n) : ℝ := -(pairwiseScore h J s + V (spikeCount s))

/-- For `n` cells with real fields `h`, pair couplings `J` and count potential `V`, the
partition function is the sum of `exp(−E(s))` over all subsets of the cells, including silence.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(3), (20);
https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def partition (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ) : ℝ :=
  ∑ s : Pattern n, Real.exp (-energy h J V s)

/-- For every finite population and real fields `h`, unordered-pair couplings `J`, and count
potential `V`, the K-pairwise mass of pattern `s` is `exp(−E(s))/Z`, where
`−E(s) = ∑ᵢ∈ₛ hᵢ + ∑ᵢ<ⱼ∈ₛ Jᵢⱼ + V(|s|)` and `Z` sums this exponential over all patterns.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4), (20),
in spike-indicator coordinates; https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def kPairwiseLaw (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ) :
    Pattern n → ℝ := Real.softmax (fun s => -energy h J V s)

/-- For `n` cells with real fields `h` and unordered-pair couplings `J`, the pairwise law is
the K-pairwise law with zero count potential: the mass is proportional to the exponential of
the sum of the fields of active cells and the couplings of coactive pairs.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eq. (19), in spike-indicator
coordinates; https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def pairwiseLaw (h : Fin n → ℝ) (J : CellPair n → ℝ) : Pattern n → ℝ :=
  kPairwiseLaw h J (fun _ => 0)

/-- For any `n` and real parameters `h,J,V`, the partition function is strictly positive.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (3), (20);
positivity derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem partition_pos (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ) :
    0 < partition h J V := Real.sum_exp_pos _

/-- For any `n`, real parameters `h,J,V`, and pattern `s`, its K-pairwise mass is positive.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1), (20);
positivity derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem kPairwiseLaw_pos (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (s : Pattern n) : 0 < kPairwiseLaw h J V s := Real.softmax_pos _ _

/-- For any `n` and real parameters `h,J,V`, the K-pairwise masses sum to one over all patterns.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(3), (20);
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem sum_kPairwiseLaw (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ) :
    ∑ s, kPairwiseLaw h J V s = 1 := Real.sum_softmax _

/-- For any real pattern weights `p,q` on `n` cells, this means that the total weights of
patterns containing `i` agree for every cell `i`, and those containing both ends of `e` agree
for every pair `e`. For probability laws these are the first and second spike-indicator moments.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (4), (19), in
spike-indicator coordinates; https://doi.org/10.1371/journal.pcbi.1003408. -/
def MatchPairwise (p q : Pattern n → ℝ) : Prop :=
  (∀ i : Fin n, (∑ s : Pattern n with i ∈ s, p s) = ∑ s : Pattern n with i ∈ s, q s) ∧
    ∀ e : CellPair n, (∑ s : Pattern n with e.val.1 ∈ s ∧ e.val.2 ∈ s, p s) =
      ∑ s : Pattern n with e.val.1 ∈ s ∧ e.val.2 ∈ s, q s

/-- For any real weights `p` on the patterns of `n` cells and count `k ∈ {0,…,n}`, the count
mass is the sum of `p(s)` over patterns of size `k`. For a probability law it is `P(K = k)`.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (14)–(17), (20);
https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def countMass (p : Pattern n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ s : Pattern n with spikeCount s = k, p s

/-- For any `n` and any real pattern weights `p`, the mass at count zero is the weight of
the empty (all-silent) pattern, with no normalization assumption.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, “Entropy”, immediately before
Eq. (30); extension to arbitrary real weights derived here;
https://doi.org/10.1371/journal.pcbi.1003408. -/
@[simp] theorem countMass_zero (p : Pattern n → ℝ) : countMass p 0 = p ∅ := by
  have hz (s : Pattern n) : spikeCount s = 0 ↔ s = ∅ := by
    rw [Fin.ext_iff]; exact Finset.card_eq_zero
  simp [countMass, Finset.sum_filter, hz]

private theorem mean_indicators {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ)
    (A : β → α → Prop) [∀ i, DecidablePred (A i)] (w : β → ℝ) :
    ∑ s, p s * (∑ i, if A i s then w i else 0) = ∑ i, (∑ s with A i s, p s) * w i := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

private theorem mean_pairwiseScore (h : Fin n → ℝ) (J : CellPair n → ℝ)
    {p q : Pattern n → ℝ} (hm : MatchPairwise p q) :
    ∑ s, p s * pairwiseScore h J s = ∑ s, q s * pairwiseScore h J s := by
  have fields (s : Pattern n) : (∑ i ∈ s, h i) = ∑ i, if i ∈ s then h i else 0 :=
    (Fintype.sum_ite_mem s h).symm
  simp only [pairwiseScore, fields, mul_add, sum_add_distrib]
  rw [mean_indicators p (fun i s => i ∈ s) h, mean_indicators q (fun i s => i ∈ s) h,
    mean_indicators p (fun (e : CellPair n) s => e.val.1 ∈ s ∧ e.val.2 ∈ s) J,
    mean_indicators q (fun (e : CellPair n) s => e.val.1 ∈ s ∧ e.val.2 ∈ s) J]
  simp only [hm.1, hm.2]

private theorem mean_countPotential (V : Fin (n + 1) → ℝ) {p q : Pattern n → ℝ}
    (hc : ∀ k, countMass p k = countMass q k) :
    ∑ s, p s * V (spikeCount s) = ∑ s, q s * V (spikeCount s) := by
  have expand (s : Pattern n) : V (spikeCount s) = ∑ k, if spikeCount s = k then V k else 0 :=
    (Fintype.sum_ite_eq _ V).symm
  simp only [countMass] at hc
  simp only [expand, mean_indicators p (fun k s => spikeCount s = k) V,
    mean_indicators q (fun k s => spikeCount s = k) V, hc]

private theorem entropy_of_matching_score {α : Type*} [Fintype α] [Nonempty α] (z p : α → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hm : ∑ s, p s * z s = ∑ s, Real.softmax z s * z s) :
    (∑ s, Real.negMulLog (p s)) ≤ ∑ s, Real.negMulLog (Real.softmax z s) ∧
      ((∑ s, Real.negMulLog (p s)) = ∑ s, Real.negMulLog (Real.softmax z s) ↔
        p = Real.softmax z) := by
  have h := Real.softmax_minimizes_entropyRegularizedCost zero_lt_one (fun s => -z s) p hp hs
  simp only [neg_neg, div_one, Real.entropyRegularizedCost, one_mul, mul_neg,
    sum_add_distrib, sum_neg_distrib, hm] at h
  simp only [Real.negMulLog_eq_neg, sum_neg_distrib]
  exact ⟨by linarith [h.1], fun he => h.2.mp (by linarith), fun he => by rw [he]⟩

/-- For any `n` and real `h,J,V`, let `q` be the K-pairwise law. If real pattern masses `p`
are nonnegative, sum to one, and match `q` in all single-cell firing probabilities, all distinct
pair co-firing probabilities, and all count masses `P(K=k)` for `0 ≤ k ≤ n`, then `H(p) ≤ H(q)`
with equality exactly when `p = q`. Entropy is in nats, with zero-mass terms zero; `p` need
not have full support. The conclusion concerns the law, not uniqueness of its parameters.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4), (20);
equality case derived by Gibbs' inequality; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem kPairwiseLaw_maxEntropy (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (p : Pattern n → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hm : MatchPairwise p (kPairwiseLaw h J V))
    (hc : ∀ k, countMass p k = countMass (kPairwiseLaw h J V) k) :
    (∑ s, Real.negMulLog (p s)) ≤ ∑ s, Real.negMulLog (kPairwiseLaw h J V s) ∧
      ((∑ s, Real.negMulLog (p s)) = ∑ s, Real.negMulLog (kPairwiseLaw h J V s) ↔
        p = kPairwiseLaw h J V) := by
  apply entropy_of_matching_score _ _ hp hs
  simpa only [kPairwiseLaw, energy, neg_neg, mul_add, sum_add_distrib] using
    congrArg₂ (· + ·) (mean_pairwiseScore h J hm) (mean_countPotential V hc)

/-- For `n` cells with real fields `h` and real unordered-pair couplings `J`, a nonnegative
pattern law `p` of total mass one matching the pairwise law's single-cell and pair firing
probabilities has no greater entropy in nats. Equality holds exactly at the pairwise law,
without any synchrony-count constraint or strict positivity hypothesis on `p`.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4), (19);
equality case derived by Gibbs' inequality; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem pairwiseLaw_maxEntropy (h : Fin n → ℝ) (J : CellPair n → ℝ) (p : Pattern n → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) (hm : MatchPairwise p (pairwiseLaw h J)) :
    (∑ s, Real.negMulLog (p s)) ≤ ∑ s, Real.negMulLog (pairwiseLaw h J s) ∧
      ((∑ s, Real.negMulLog (p s)) = ∑ s, Real.negMulLog (pairwiseLaw h J s) ↔
        p = pairwiseLaw h J) := by
  apply entropy_of_matching_score _ _ hp hs
  simpa only [energy, neg_neg, add_zero, pairwiseLaw, kPairwiseLaw] using mean_pairwiseScore h J hm

/-- For any `n`, real `h,J,V`, and real `a,b`, replacing `V(k)` by `V(k) + a k + b`
and every field `hᵢ` by `hᵢ − a` leaves the normalized K-pairwise law unchanged at every
pattern. A linear shift of the potential alone is not asserted to preserve the law.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Methods, “Parametrization
of the K-pairwise model”, affine part in 0/1 coordinates;
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem kPairwiseLaw_affine_gauge (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (a b : ℝ) : kPairwiseLaw (fun i => h i - a) J (fun k => V k + a * (k.val : ℝ) + b) =
      kPairwiseLaw h J V := by
  have shift (s : Pattern n) :
      -energy (fun i => h i - a) J (fun k => V k + a * (k.val : ℝ) + b) s =
      -energy h J V s + b := by
    simp only [energy, neg_neg, pairwiseScore, sum_sub_distrib, sum_const, nsmul_eq_mul, spikeCount]
    ring
  funext s
  simpa only [kPairwiseLaw, shift] using Real.softmax_add_const (fun t => -energy h J V t) b s

/-- Fix `n`, real fields, real pair couplings and a real count potential. If `i` is not in the
set `s` of cells firing among the other `n − 1`, the conditional probability that `i` fires given
all the other cells is `q(s∪{i}) / (q(s∪{i}) + q(s))`. It is the logistic function of `hᵢ`
plus the couplings from `i` to cells in `s`, plus `V(|s|+1) − V(|s|)`. With `V = 0` this
reduces to the pairwise effective field. The other cells' states are fixed, not marginalized.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (19)–(20), (25)–(26).
The sigmoid argument here is the Gibbs log odds, `E(silent) − E(firing)`; it is **−2 times**
the effective field printed in Eq. (25), p. 10. Derived directly from the two Gibbs masses;
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem conditional_spike_probability (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (i : Fin n) (s : Pattern n) (hi : i ∉ s) :
    kPairwiseLaw h J V (insert i s) / (kPairwiseLaw h J V (insert i s) + kPairwiseLaw h J V s) =
      Real.sigmoid (h i + (∑ e : CellPair n, if (e.val.1 = i ∧ e.val.2 ∈ s) ∨
        (e.val.1 ∈ s ∧ e.val.2 = i) then J e else 0) + V (spikeCount (insert i s)) -
        V (spikeCount s)) := by
  let incident (e : CellPair n) : ℝ := if (e.val.1 = i ∧ e.val.2 ∈ s) ∨
    (e.val.1 ∈ s ∧ e.val.2 = i) then J e else 0
  have splitPair (e : CellPair n) :
      (if e.val.1 ∈ insert i s ∧ e.val.2 ∈ insert i s then J e else 0) =
        (if e.val.1 ∈ s ∧ e.val.2 ∈ s then J e else 0) + incident e := by
    have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property
    simp only [incident, mem_insert]
    split_ifs <;> grind
  let d := h i + (∑ e, incident e) + V (spikeCount (insert i s)) - V (spikeCount s)
  have hd : energy h J V s - energy h J V (insert i s) = d := by
    simp only [energy, pairwiseScore, sum_insert hi, splitPair, sum_add_distrib, d]
    ring
  let q := kPairwiseLaw h J V
  have hq (t : Pattern n) : 0 < q t := kPairwiseLaw_pos h J V t
  have odds : q s / q (insert i s) = Real.exp (-d) := by
    rw [← Real.exp_log (div_pos (hq s) (hq (insert i s))),
      Real.log_div (hq s).ne' (hq (insert i s)).ne']
    congr 1
    simp only [q, kPairwiseLaw, Real.log_softmax]
    linarith [hd]
  change q (insert i s) / (q (insert i s) + q s) = Real.sigmoid d
  rw [Real.sigmoid_def, ← odds]
  field_simp [(hq (insert i s)).ne', (add_pos (hq (insert i s)) (hq s)).ne']

section Fitting

variable {ι : Type*} [Fintype ι]

/-- For a finite list of real statistics `f(s)ᵢ` on the spike patterns of `n` cells and real
couplings `gᵢ`, the probability of `s` is proportional to `exp(∑ᵢ gᵢ f(s)ᵢ)`, normalized by
the sum over all patterns. The index set of statistics may be empty.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4);
https://doi.org/10.1371/journal.pcbi.1003408. -/
noncomputable def featureLaw (f : Pattern n → ι → ℝ) (g : ι → ℝ) : Pattern n → ℝ :=
  Real.softmax (fun s => g ⬝ᵥ f s)

private noncomputable def criterion (p z : Pattern n → ℝ) : ℝ := z ⬝ᵥ p - Real.logSumExp z

private theorem criterion_eq (p z : Pattern n → ℝ) (hp : ∑ s, p s = 1) :
    criterion p z = ∑ s, p s * Real.log (Real.softmax z s) := by
  simp only [criterion, Real.log_softmax, mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul]
  rw [dotProduct_comm]; rfl

private theorem criterion_shift (p z : Pattern n → ℝ) (hp : ∑ s, p s = 1) (c : ℝ) :
    criterion p (fun s => z s + c) = criterion p z := by
  simp only [criterion_eq _ _ hp, Real.softmax_add_const]

private theorem mean_score (f : Pattern n → ι → ℝ) (g : ι → ℝ) (p : Pattern n → ℝ) :
    (fun s => g ⬝ᵥ f s) ⬝ᵥ p = g ⬝ᵥ fun i => (fun s => f s i) ⬝ᵥ p := by
  simp only [dotProduct, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem criterion_gap (f : Pattern n → ι → ℝ) (p : Pattern n → ℝ) (g v : ι → ℝ)
    (hm : ∀ i, (fun s => f s i) ⬝ᵥ p = (fun s => f s i) ⬝ᵥ featureLaw f g) :
    criterion p (fun s => g ⬝ᵥ f s) - criterion p (fun s => v ⬝ᵥ f s) =
      ∑ s, featureLaw f g s * Real.log (featureLaw f g s / featureLaw f v s) := by
  let q := featureLaw f g
  have transfer (w : ι → ℝ) : criterion p (fun s => w ⬝ᵥ f s) =
      criterion q (fun s => w ⬝ᵥ f s) := by simp only [criterion, mean_score, hm, q]
  rw [transfer g, transfer v, criterion_eq q _ (Real.sum_softmax _),
    criterion_eq q _ (Real.sum_softmax _)]
  have hlog (s : Pattern n) : Real.log (featureLaw f g s / featureLaw f v s) =
      Real.log (featureLaw f g s) - Real.log (featureLaw f v s) :=
    Real.log_div (Real.softmax_pos (fun t => g ⬝ᵥ f t) s).ne'
      (Real.softmax_pos (fun t => v ⬝ᵥ f t) s).ne'
  simp only [hlog, mul_sub, sum_sub_distrib]
  rfl

private theorem modelKL (f : Pattern n → ι → ℝ) (g v : ι → ℝ) :
    0 ≤ ∑ s, featureLaw f g s * Real.log (featureLaw f g s / featureLaw f v s) ∧
      ((∑ s, featureLaw f g s * Real.log (featureLaw f g s / featureLaw f v s)) = 0 ↔
        ∀ s, featureLaw f g s = featureLaw f v s) :=
  Real.sum_mul_log_div_nonneg_eq_zero_iff _ _ (fun _ => (Real.softmax_pos _ _).le)
    (fun _ => (Real.softmax_pos _ _).le) (fun _ he => ((Real.softmax_pos _ _).ne' he).elim)
    ((Real.sum_softmax _).trans (Real.sum_softmax _).symm)

/-- For a finite family of real spike statistics `f` on `n` cells, real couplings `g`, and
weights `p` of sum one, `g` globally maximizes `∑ₛ p(s) log q(s)` over the finite Gibbs
family exactly when all model means of `f` equal their `p`-means. For empirical probabilities
this is mean log-likelihood, including data with zero masses. The algebraic equivalence only
requires normalization, not nonnegativity of `p` or independence of the statistics.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4) and Methods,
“Learning maximum entropy models from data”; converse by differentiating the log-partition;
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem likelihood_max_iff_match (f : Pattern n → ι → ℝ) (g : ι → ℝ) (p : Pattern n → ℝ)
    (hp : ∑ s, p s = 1) :
    (∀ v, (∑ s, p s * Real.log (featureLaw f v s)) ≤ ∑ s, p s * Real.log (featureLaw f g s)) ↔
      ∀ i, (fun s => f s i) ⬝ᵥ p = (fun s => f s i) ⬝ᵥ featureLaw f g := by
  classical
  simp only [featureLaw, ← criterion_eq _ _ hp]
  constructor
  · intro h i
    let z := fun s => g ⬝ᵥ f s
    let v := fun s => f s i
    have line (t : ℝ) : (fun s => (g + t • Pi.single i 1) ⬝ᵥ f s) = z + t • v := by
      funext s; simp [z, v, add_dotProduct, smul_dotProduct, single_dotProduct]
    have hloc : IsLocalMax (fun t : ℝ => criterion p (z + t • v)) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      change criterion p (z + t • v) ≤ criterion p (z + (0 : ℝ) • v)
      rw [zero_smul, add_zero, ← line t]
      exact h (g + t • Pi.single i 1)
    have hlin := Real.hasDerivAt_line_of_hasFDerivAt (Real.hasFDerivAt_dotProduct p z) v
    exact sub_eq_zero.mp (hloc.hasDerivAt_eq_zero (hlin.sub (Real.hasDerivAt_logSumExp_line z v)))
  · intro hm v
    exact sub_nonneg.mp ((criterion_gap f p g v hm).symm ▸ (modelKL f g v).1)

/-- For a finite set of spike statistics `f`, real parameter `g` and nonnegative data weights
`p` of mass one, minimizing `KL(p ‖ q)` over the Gibbs family is equivalent to matching every
measured statistic. Zero data masses contribute zero; all model masses are positive.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4);
KL formulation derived here from mean log-likelihood;
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem kl_min_iff_match (f : Pattern n → ι → ℝ) (g : ι → ℝ) (p : Pattern n → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) :
    (∀ v, (∑ s, p s * Real.log (p s / featureLaw f g s)) ≤
      ∑ s, p s * Real.log (p s / featureLaw f v s)) ↔
      ∀ i, (fun s => f s i) ⬝ᵥ p = (fun s => f s i) ⬝ᵥ featureLaw f g := by
  have term (v : ι → ℝ) (s : Pattern n) : p s * Real.log (p s / featureLaw f v s) =
      p s * Real.log (p s) - p s * Real.log (featureLaw f v s) := by
    rcases (hp s).eq_or_lt with he | hpos
    · simp [← he]
    · have hv : 0 < featureLaw f v s := Real.softmax_pos _ _
      rw [Real.log_div hpos.ne' hv.ne', mul_sub]
  simpa only [term, sum_sub_distrib, sub_le_sub_iff_left] using likelihood_max_iff_match f g p hs

/-- For a finite family of real spike statistics `f`, suppose that a linear combination constant
across all patterns can have only zero coefficients (independence modulo constants). Then two
parameter vectors whose Gibbs laws have the same means for every statistic are equal. This
does not impose minimality on a redundant, ungauged K-pairwise model.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, after Eq. (4) and Methods,
“Parametrization of the K-pairwise model”; minimality hypothesis and proof derived here;
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem parameters_eq_of_match (f : Pattern n → ι → ℝ)
    (hmin : ∀ (u : ι → ℝ) (c : ℝ), (∀ s, u ⬝ᵥ f s = c) → u = 0) (g v : ι → ℝ)
    (hm : ∀ i, (fun s => f s i) ⬝ᵥ featureLaw f g = (fun s => f s i) ⬝ᵥ featureLaw f v) :
    g = v := by
  let p := featureLaw f g
  have hs : ∑ s, p s = 1 := Real.sum_softmax _
  have a := (likelihood_max_iff_match f g p hs).2 (fun _ => rfl) v
  have b := (likelihood_max_iff_match f v p hs).2 hm g
  have equal := le_antisymm b a
  simp only [featureLaw, ← criterion_eq _ _ hs] at equal
  have gap := criterion_gap f p g v (fun _ => rfl)
  have he := (modelKL f g v).2.mp (gap.symm.trans (sub_eq_zero.mpr equal))
  apply sub_eq_zero.mp
  apply hmin (g - v) (Real.logSumExp (fun s => g ⬝ᵥ f s) - Real.logSumExp (fun s => v ⬝ᵥ f s))
  intro s
  have hl := congrArg Real.log (he s)
  simp only [featureLaw, Real.log_softmax] at hl
  rw [sub_dotProduct]; linarith

-- Normalize the log scores before applying compactness. Even if the raw parameters can
-- drift along a gauge, log probabilities at least as good as the uniform baseline stay in a box.
private theorem exists_max_criterion (f : Pattern n → ι → ℝ) (p : Pattern n → ℝ)
    (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) :
    ∃ g : ι → ℝ, ∀ v : ι → ℝ,
      criterion p (fun s => v ⬝ᵥ f s) ≤ criterion p (fun s => g ⬝ᵥ f s) := by
  let A : ((ι → ℝ) × ℝ) →ₗ[ℝ] (Pattern n → ℝ) :=
    { toFun := fun t s => t.1 ⬝ᵥ f s + t.2
      map_add' := fun x y => by ext s; simp [add_dotProduct]; ring
      map_smul' := fun c x => by ext s; simp [smul_dotProduct, mul_add] }
  let z (g : ι → ℝ) := fun s => g ⬝ᵥ f s
  let u (g : ι → ℝ) := fun s => Real.log (featureLaw f g s)
  let c := criterion p (z 0)
  let B : Set (Pattern n → ℝ) := Set.Icc (fun s => c / p s) 0 ∩ A.range
  have repr (g : ι → ℝ) : u g = A (g, -Real.logSumExp (z g)) := by
    funext s; simp [A, z, u, featureLaw, Real.log_softmax, sub_eq_add_neg]
  have same (g : ι → ℝ) : criterion p (u g) = criterion p (z g) := by
    rw [repr]; exact criterion_shift _ _ hs _
  have inBox (g : ι → ℝ) (hc : c ≤ criterion p (z g)) : u g ∈ B := by
    have hn (s : Pattern n) : u g s ≤ 0 := by
      apply Real.log_nonpos (Real.softmax_pos _ _).le
      exact (single_le_sum (f := featureLaw f g) (fun t _ => (Real.softmax_pos _ t).le)
        (mem_univ s)).trans (Real.sum_softmax _).le
    refine ⟨⟨fun s => (div_le_iff₀ (hp s)).2 ?_, hn⟩, ⟨_, (repr g).symm⟩⟩
    rw [criterion_eq _ _ hs] at hc
    have bound := single_le_sum (f := fun t => -(p t * u g t))
      (fun t _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp t).le (hn t))) (mem_univ s)
    simp only [sum_neg_distrib, neg_le_neg_iff] at bound
    simpa only [mul_comm (u g s)] using hc.trans bound
  have hcompact : IsCompact B := isCompact_Icc.inter_right A.range.isClosed_of_finiteDimensional
  have hcont : Continuous (criterion p) := by
    exact (Real.dotL p).continuous.sub (continuous_iff_continuousAt.mpr
      fun x => (Real.hasFDerivAt_logSumExp x).continuousAt) |>.congr (fun x => by
        simp [criterion])
  obtain ⟨x, hx, hbest⟩ := hcompact.exists_isMaxOn ⟨_, inBox 0 le_rfl⟩ hcont.continuousOn
  obtain ⟨⟨g,b⟩, rfl⟩ := hx.2
  have best (v : ι → ℝ) (hv : c ≤ criterion p (z v)) : criterion p (z v) ≤ criterion p (z g) := by
    have h : criterion p (u v) ≤ criterion p (A (g, b)) := hbest (inBox v hv)
    rwa [same, show criterion p (A (g,b)) = criterion p (z g) from criterion_shift _ _ hs _] at h
  refine ⟨g, fun v => ?_⟩
  by_cases hv : c ≤ criterion p (z v)
  · exact best v hv
  · exact (le_of_not_ge hv).trans (best 0 le_rfl)

/-- Given a finite family `f` of real observables on binary patterns of `n` cells, any prescribed
means realized by a strictly positive probability law `p` are simultaneously realized by a Gibbs
law with finite real couplings. No independence or nonredundancy of the features is required;
the conclusion is existence of a fit, not uniqueness of a redundant parameterization.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4);
full-support case derived by compactness; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem exists_featureLaw_fit (f : Pattern n → ι → ℝ) (p : Pattern n → ℝ)
    (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) :
    ∃ g, ∀ i, (fun s => f s i) ⬝ᵥ p = (fun s => f s i) ⬝ᵥ featureLaw f g := by
  obtain ⟨g, hg⟩ := exists_max_criterion f p hp hs
  refine ⟨g, (likelihood_max_iff_match f g p hs).1 fun v => ?_⟩
  simpa only [featureLaw, ← criterion_eq _ _ hs] using hg v

/-- For any finite family of real spike statistics `f` on `n` cells and any couplings `g`, a
nonnegative pattern law `p` of mass one matching every model mean has entropy in nats bounded
by the model entropy. Equality holds exactly at the Gibbs law, including competitors with
zero masses. No independence of the statistics is required.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4);
strict optimality derived by Gibbs' inequality; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem featureLaw_maxEntropy (f : Pattern n → ι → ℝ) (g : ι → ℝ) (p : Pattern n → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hm : ∀ i, (fun s => f s i) ⬝ᵥ p = (fun s => f s i) ⬝ᵥ featureLaw f g) :
    (∑ s, Real.negMulLog (p s)) ≤ ∑ s, Real.negMulLog (featureLaw f g s) ∧
      ((∑ s, Real.negMulLog (p s)) = ∑ s, Real.negMulLog (featureLaw f g s) ↔
        p = featureLaw f g) := by
  apply entropy_of_matching_score _ _ hp hs
  have he : (fun s => g ⬝ᵥ f s) ⬝ᵥ p = (fun s => g ⬝ᵥ f s) ⬝ᵥ featureLaw f g := by
    simp only [mean_score, hm]
  change p ⬝ᵥ (fun s => g ⬝ᵥ f s) = featureLaw f g ⬝ᵥ (fun s => g ⬝ᵥ f s)
  rwa [dotProduct_comm p, dotProduct_comm (featureLaw f g)]

/-- For finitely many real spike statistics `f` on `n` cells, if every linear combination
constant on all patterns has zero coefficients, the log-partition function of the Gibbs law
is strictly convex on the entire real parameter space. Redundant statistics are not covered.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, after Eq. (4); strictness
under minimality derived here from Gibbs' inequality;
https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem strictConvexOn_logPartition (f : Pattern n → ι → ℝ)
    (hmin : ∀ (u : ι → ℝ) (c : ℝ), (∀ s, u ⬝ᵥ f s = c) → u = 0) :
    StrictConvexOn ℝ Set.univ (fun g : ι → ℝ => Real.logSumExp (fun s => g ⬝ᵥ f s)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  let r := a • x + b • y
  let q := featureLaw f r
  let z (v : ι → ℝ) := fun s => v ⬝ᵥ f s
  have gap (v : ι → ℝ) := criterion_gap f q r v (fun _ => rfl)
  have opt (v : ι → ℝ) : criterion q (z v) ≤ criterion q (z r) :=
    sub_nonneg.mp ((gap v).symm ▸ (modelKL f r v).1)
  have unique (v : ι → ℝ) (hv : criterion q (z v) = criterion q (z r)) : r = v := by
    have he := (modelKL f r v).2.mp ((gap v).symm.trans (sub_eq_zero.mpr hv.symm))
    exact parameters_eq_of_match f hmin r v (fun _ => by rw [funext he])
  have strict : a * criterion q (z x) + b * criterion q (z y) < criterion q (z r) := by
    calc a * criterion q (z x) + b * criterion q (z y)
        < a * criterion q (z r) + b * criterion q (z r) := by
          by_cases hx : criterion q (z x) = criterion q (z r)
          · have hy := lt_of_le_of_ne (opt y)
              (fun he => hxy ((unique x hx).symm.trans (unique y he)))
            rw [hx]; exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hy hb)
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_ne (opt x) hx) ha)
              (mul_le_mul_of_nonneg_left (opt y) hb.le)
      _ = _ := by rw [← add_mul, hab, one_mul]
  have wz : z r = a • z x + b • z y := by ext s; simp [z, r, add_dotProduct, smul_dotProduct]
  have lin : z r ⬝ᵥ q = a * (z x ⬝ᵥ q) + b * (z y ⬝ᵥ q) := by
    rw [wz, add_dotProduct, smul_dotProduct, smul_dotProduct]; rfl
  change Real.logSumExp (z r) < a * Real.logSumExp (z x) + b * Real.logSumExp (z y)
  simp only [criterion, lin] at strict
  linarith

end Fitting

private abbrev SpikeIndex (n : ℕ) := Fin n ⊕ (CellPair n ⊕ Fin (n + 1))

private noncomputable def stats (s : Pattern n) : SpikeIndex n → ℝ :=
  Sum.elim (fun i => if i ∈ s then 1 else 0) (Sum.elim
    (fun e => if e.val.1 ∈ s ∧ e.val.2 ∈ s then 1 else 0)
    (fun k => if spikeCount s = k then 1 else 0))

private theorem stats_law (g : SpikeIndex n → ℝ) : featureLaw stats g =
    kPairwiseLaw (fun i => g (.inl i)) (fun e => g (.inr (.inl e)))
      (fun k => g (.inr (.inr k))) := by
  unfold featureLaw kPairwiseLaw
  congr 1
  funext s
  simp [energy, pairwiseScore, dotProduct, Fintype.sum_sum_type, stats, mul_ite, add_assoc]

private theorem stats_match (p q : Pattern n → ℝ) :
    (∀ i, (fun s => stats s i) ⬝ᵥ p = (fun s => stats s i) ⬝ᵥ q) ↔
      MatchPairwise p q ∧ ∀ k, countMass p k = countMass q k := by
  simp only [Sum.forall, stats, Sum.elim_inl, Sum.elim_inr, dotProduct, ite_mul, one_mul, zero_mul,
    MatchPairwise, countMass, sum_filter]
  tauto

/-- In a population of any finite size `n`, every strictly positive pattern law `p` of total
mass one admits real fields, pair couplings, and count potentials whose K-pairwise law matches
all its first moments, distinct-pair moments, and count probabilities. In particular, `p` may
be any full-support witness for the measured moments, not necessarily the empirical law itself.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4), (20);
full-support fitting conclusion derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem exists_kPairwiseLaw_fit (p : Pattern n → ℝ) (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) :
    ∃ h J V, MatchPairwise p (kPairwiseLaw h J V) ∧
      ∀ k, countMass p k = countMass (kPairwiseLaw h J V) k := by
  obtain ⟨g,hg⟩ := exists_featureLaw_fit stats p hp hs
  rw [stats_law] at hg
  exact ⟨_, _, _, (stats_match _ _).mp hg⟩

/-- For any `n`, fixed real `h,J,V`, and weights `p` on patterns of total mass one, the
K-pairwise law maximizes the mean log-likelihood over all other fields, distinct-pair couplings
and count potentials if and only if it matches every first, second and count moment of `p`.
For empirical frequencies this is maximum likelihood. Redundant parameters are allowed.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (4), (19)–(20);
converse by differentiating the log-partition; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem kPairwiseLikelihood_max_iff (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ)
    (p : Pattern n → ℝ) (hp : ∑ s, p s = 1) :
    (∀ h' J' V', (∑ s, p s * Real.log (kPairwiseLaw h' J' V' s)) ≤
      ∑ s, p s * Real.log (kPairwiseLaw h J V s)) ↔
      MatchPairwise p (kPairwiseLaw h J V) ∧
        ∀ k, countMass p k = countMass (kPairwiseLaw h J V) k := by
  let pack (u : Fin n → ℝ) (w : CellPair n → ℝ) (v : Fin (n + 1) → ℝ) : SpikeIndex n → ℝ :=
    Sum.elim u (Sum.elim w v)
  have eqv := likelihood_max_iff_match stats (pack h J V) p hp
  rw [stats_match] at eqv
  simp only [stats_law, pack, Sum.elim_inl, Sum.elim_inr] at eqv
  constructor
  · intro hall; exact eqv.mp (fun g => hall _ _ _)
  · intro hm h' J' V'; exact eqv.mpr hm (pack h' J' V')

/-- For a population of any finite size, if the single-cell and pairwise firing probabilities
are realized by positive pattern masses `p` summing to one, some pairwise model matches them.
No constraint on the fitted population-count distribution is imposed.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, Eqs. (1)–(4), (19);
full-support fitting conclusion derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem exists_pairwiseLaw_fit (p : Pattern n → ℝ) (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) :
    ∃ h J, MatchPairwise p (pairwiseLaw h J) := by
  let f (s : Pattern n) : Fin n ⊕ CellPair n → ℝ := Sum.elim
    (fun i => stats s (.inl i)) (fun e => stats s (.inr (.inl e)))
  obtain ⟨g,hg⟩ := exists_featureLaw_fit f p hp hs
  have law : featureLaw f g = pairwiseLaw (fun i => g (.inl i)) (fun e => g (.inr e)) := by
    unfold featureLaw pairwiseLaw kPairwiseLaw
    congr 1; funext s
    simp [energy, pairwiseScore, dotProduct, Fintype.sum_sum_type, stats, f, mul_ite]
  rw [law] at hg
  refine ⟨fun i => g (.inl i), fun e => g (.inr e), fun i => ?_, fun e => ?_⟩
  · simpa only [f, stats, Sum.elim_inl, dotProduct, ite_mul, one_mul, zero_mul, sum_filter] using
      hg (.inl i)
  · simpa only [f, stats, Sum.elim_inr, Sum.elim_inl, dotProduct, ite_mul, one_mul, zero_mul,
      sum_filter] using hg (.inr e)

/-- For `n` cells, two pairwise laws with the same single-cell and distinct-pair firing
probabilities have identical real fields and unordered-pair couplings. There is no count
potential in this assertion. Silence anchors the constant score, and singleton and two-cell
patterns identify the remaining coefficients, including for populations with no pairs.

Sources: Tkačik et al., PLoS Comput. Biol. 10 (2014), e1003408, after Eq. (4) and Eq. (19);
identification in 0/1 coordinates derived here; https://doi.org/10.1371/journal.pcbi.1003408. -/
theorem pairwise_parameters_eq {h u : Fin n → ℝ} {J W : CellPair n → ℝ}
    (hm : MatchPairwise (pairwiseLaw h J) (pairwiseLaw u W)) : h = u ∧ J = W := by
  have hm' : MatchPairwise (pairwiseLaw u W) (pairwiseLaw h J) :=
    ⟨fun i => (hm.1 i).symm, fun e => (hm.2 e).symm⟩
  have a := pairwiseLaw_maxEntropy u W (pairwiseLaw h J) (fun s => (kPairwiseLaw_pos _ _ _ s).le)
    (sum_kPairwiseLaw _ _ _) hm
  have b := pairwiseLaw_maxEntropy h J (pairwiseLaw u W) (fun s => (kPairwiseLaw_pos _ _ _ s).le)
    (sum_kPairwiseLaw _ _ _) hm'
  have he := a.2.mp (le_antisymm a.1 b.1)
  have shift (s : Pattern n) := congrArg Real.log (congrFun he s)
  simp only [pairwiseLaw, kPairwiseLaw, Real.log_softmax, energy, neg_neg, add_zero] at shift
  have anchor := shift ∅
  have empty (h : Fin n → ℝ) (J : CellPair n → ℝ) : pairwiseScore h J ∅ = 0 := by
    simp [pairwiseScore]
  rw [empty, empty] at anchor
  have score (s : Pattern n) : pairwiseScore h J s = pairwiseScore u W s := by
    linarith [shift s]
  have one (h : Fin n → ℝ) (J : CellPair n → ℝ) (i : Fin n) : pairwiseScore h J {i} = h i := by
    have noPair (e : CellPair n) :
        ¬(e.val.1 ∈ ({i} : Pattern n) ∧ e.val.2 ∈ ({i} : Pattern n)) := by
      simp only [mem_singleton]; intro ⟨h₁,h₂⟩; exact (ne_of_lt e.property) (h₁.trans h₂.symm)
    simp only [pairwiseScore, sum_singleton, ite_eq_right (noPair _), sum_const_zero, add_zero]
  have fields : h = u := funext fun i => by simpa only [one] using score {i}
  refine ⟨fields, funext fun e => ?_⟩
  have active (t : CellPair n) : (t.val.1 ∈ ({e.val.1, e.val.2} : Pattern n) ∧
      t.val.2 ∈ ({e.val.1, e.val.2} : Pattern n)) ↔ t = e := by
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx,hy⟩
      have he' := e.property
      have ht := t.property
      apply Subtype.ext
      apply Prod.ext <;> grind
    · rintro rfl; simp
  have both := score {e.val.1, e.val.2}
  simpa only [pairwiseScore, active, Fintype.sum_ite_eq', fields, add_right_inj] using both

end NeuralSpiking
