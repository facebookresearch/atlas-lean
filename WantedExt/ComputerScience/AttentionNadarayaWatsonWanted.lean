/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Softmax self-attention as a Nadaraya–Watson kernel smoother

On the unit sphere, softmax attention with inverse temperature $β$ is
identically the Nadaraya–Watson estimator with the Gaussian kernel
$K(r) = e^{-r^2/h}$ at bandwidth $h = 2/β$. More generally, without equal
key norms, softmax attention is the kernel smoother with the exponential
kernel $K(q, k) = e^{β⟨q, k⟩}$.
-/

namespace Cslib.MachineLearning.Attention.NadarayaWatson

/-- Gaussian kernel $K(r) = e^{-r^2/h}$ with bandwidth $h$. -/
noncomputable def gaussianKernel (h r : ℝ) : ℝ := Real.exp (-(r ^ 2) / h)

/-- Exponential kernel $K(q, k) = e^{β⟨q, k⟩}$ with inverse temperature $β$. -/
noncomputable def exponentialKernel {dk : ℕ} (β : ℝ)
    (q k : EuclideanSpace ℝ (Fin dk)) : ℝ :=
  Real.exp (β * inner ℝ q k)

/-- Nadaraya–Watson kernel smoother: the $w$-weighted average of the values
$v$, that is $(∑ j, w j • v j) / ∑ m, w m$. -/
noncomputable def nadarayaWatson {ι : Type*} [Fintype ι] {dv : ℕ} (w : ι → ℝ)
    (v : ι → Fin dv → ℝ) : Fin dv → ℝ :=
  (∑ m, w m)⁻¹ • ∑ j, w j • v j

/-- **Softmax self-attention is a Nadaraya–Watson kernel smoother.** For a
query $q$ and keys $k_j$ with inverse temperature $β > 0$, the
$β$-softmax-weighted sum of the values $v_j$ equals the Nadaraya–Watson
estimator with the exponential kernel $K(q, k) = e^{β⟨q, k⟩}$. When $q$ and
the $k_j$ lie on the unit sphere, this further equals the Nadaraya–Watson
estimator with Gaussian kernel $K(r) = e^{-r^2/h}$ at bandwidth $h = 2/β$
applied to the distances $‖q - k_j‖$. For standard scaled dot-product
attention $β = 1 / √d_k$.

This is the kernel view of attention of Y.-H. H. Tsai, S. Bai, M. Yamada,
L.-P. Morency and R. Salakhutdinov, *Transformer dissection: an unified
understanding for transformer's attention via the lens of kernel*,
EMNLP-IJCNLP 2019, 4344–4353, Section 2
(`https://aclanthology.org/D19-1443/`), used by L. Collins, A. Parulekar,
A. Mokhtari, S. Sanghavi and S. Shakkottai, *In-context learning with
transformers: softmax attention adapts to function Lipschitzness*, NeurIPS
37 (2024), Section 2 and Appendix B.1
(`https://doi.org/10.52202/079017-2942`). -/
public theorem_wanted softmax_attention_eq_nadaraya_watson
    {n dk dv : ℕ} (hn : 1 ≤ n) (hdk : 1 ≤ dk) (hdv : 1 ≤ dv)
    (β : ℝ) (hβ : 0 < β)
    (q : EuclideanSpace ℝ (Fin dk)) (k : Fin n → EuclideanSpace ℝ (Fin dk))
    (v : Fin n → Fin dv → ℝ) :
    (∑ j, Cslib.MachineLearning.softmax (fun j => β * inner ℝ q (k j)) j • v j
      = nadarayaWatson (fun j => exponentialKernel β q (k j)) v)
    ∧ ((hq : q ∈ Metric.sphere 0 1) → (hk : ∀ j, k j ∈ Metric.sphere 0 1) →
      ∑ j, Cslib.MachineLearning.softmax (fun j => β * inner ℝ q (k j)) j • v j
        = nadarayaWatson (fun j => gaussianKernel (2 / β) ‖q - k j‖) v)

end Cslib.MachineLearning.Attention.NadarayaWatson
