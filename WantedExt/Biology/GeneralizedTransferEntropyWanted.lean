/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.TransferEntropy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace WantedExt.Biology.GeneralizedTransferEntropyWanted

open InformationTheory
open scoped ENNReal NNReal

def difference {Ω : Type*} {N : ℕ} (x : Fin N → ℤ → Ω → ℝ)
    (i : Fin N) (t : ℤ) (ω : Ω) : ℝ :=
  x i t ω - x i (t - 1) ω

def quantizedSignal {Ω α : Type*} {N : ℕ} (x : Fin N → ℤ → Ω → ℝ)
    (quantize : ℝ → α) (i : Fin N) (t : ℤ) (ω : Ω) : α :=
  quantize (difference x i t ω)

noncomputable def networkAverage {Ω : Type*} {N : ℕ} (x : Fin N → ℤ → Ω → ℝ)
    (t : ℤ) (ω : Ω) : ℝ :=
  (∑ i, x i t ω) / (N : ℝ)

def history {Ω α : Type*} (s : ℤ → Ω → α) (t : ℤ) (k : ℕ)
    (ω : Ω) (m : Fin k) : α :=
  s (t - (m.val : ℤ)) ω

def shiftedWindow {Ω α : Type*} {N : ℕ} (x : Fin N → ℤ → Ω → ℝ)
    (quantize : ℝ → α) (I J : Fin N) (n : ℤ) (k : ℕ) (ω : Ω) :
    α × (Fin k → α) × (Fin k → α) :=
  (quantizedSignal x quantize I (n + 1) ω,
    history (quantizedSignal x quantize I) n k ω,
    history (quantizedSignal x quantize J) (n + 1) k ω)

noncomputable def regimeLaw {Ω : Type*} {N : ℕ} (p : PMF Ω)
    (x : Fin N → ℤ → Ω → ℝ) (n : ℤ) (gHat : ℝ)
    (hE : ∃ ω ∈ {ω | networkAverage x (n + 1) ω < gHat}, ω ∈ p.support) : PMF Ω :=
  p.filter {ω | networkAverage x (n + 1) ω < gHat} hE

/-- **Generalized transfer entropy with same-bin interactions and state conditioning.**
For a discrete sampling law `p`, positive node count `N` and history length `k`, first
differentiate the fluorescence signals by `y_i(t) = x_i(t) - x_i(t - 1)` and quantize
into the finite alphabet `α`. The network average `g_t = (∑ i, x_i(t)) / N` uses the
original fluorescence. The witness `hE` expresses positive probability of
`E = {g_{n+1} < gHat}`.

The requested data is a real value `T` defined as `InformationTheory.transferEntropy q`,
where `q` is obtained by conditioning `p` on `E` before taking the joint observation
`(i_{n+1}, (i_n, …, i_{n-k+1}), (j_{n+1}, j_n, …, j_{n-k+2}))`.
Thus `T = ∑ a,u,v, q(a,u,v) log₂ ((q(a,u,v) / q(u,v)) / (q(a,u) / q(u)))`,
using real masses and the prerequisite's totalized division and zero-mass conventions.
`PMF.filter` normalizes the restriction: its masses are `1_E(ω) p(ω) / P(E)`, its
support is `E ∩ p.support`, and samples with `g_{n+1} ≥ gHat` have zero mass.

For this `q`, `InformationTheory.transferEntropy_eq_cmi` gives equality with the
conditional mutual information of the next target and shifted source history given
target history, using the coordinate order `(target-next, source-history, target-history)`.
It also gives non-negativity and the zero criterion
`q(a,u,v) q(u) = q(a,u) q(u,v)` for every `a,u,v` within the selected regime.

The source history includes `j_{n+1}`, accommodating interactions faster than an
acquisition bin. Thresholding excludes high-average samples intended to represent
synchronized network bursts; it does not guarantee that inferred relationships are
direct causal connections. No stationarity or Markov assumption is required for `q`.

Source: O. Stetter, D. Battaglia, J. Soriano and T. Geisel, "Model-free reconstruction
of excitatory neuronal connectivity from calcium imaging signals", PLoS Computational
Biology 8 (2012), e1002653, Methods ("Generalized Transfer Entropy", "Network
reconstruction"), Eqs. (10)–(11), https://doi.org/10.1371/journal.pcbi.1002653. -/
public def_wanted generalizedTransferEntropy {Ω α : Type*} [Fintype α]
    (p : PMF Ω) (N k : ℕ) (hN : 0 < N) (hk : 0 < k)
    (x : Fin N → ℤ → Ω → ℝ) (quantize : ℝ → α) (I J : Fin N)
    (n : ℤ) (gHat : ℝ)
    (hE : ∃ ω ∈ {ω | networkAverage x (n + 1) ω < gHat}, ω ∈ p.support) :
    let r := regimeLaw p x n gHat hE
    let q := r.map (shiftedWindow x quantize I J n k)
    {T : ℝ // T = transferEntropy q}

end WantedExt.Biology.GeneralizedTransferEntropyWanted
