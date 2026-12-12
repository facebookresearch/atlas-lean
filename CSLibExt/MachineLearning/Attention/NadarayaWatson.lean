/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Softmax self-attention as a Nadaraya–Watson kernel smoother

On the unit sphere, softmax attention with inverse temperature $β$ is
identically the Nadaraya–Watson estimator with the Gaussian kernel
$K(r) = e^{-r^2/h}$ at bandwidth $h = 2/β$. More generally, without equal
key norms, softmax attention is the kernel smoother with the exponential
kernel $K(q, k) = e^{β⟨q, k⟩}$.

## Main declarations

* `nadarayaWatson`: the weighted average $(∑_j w_j v_j) / ∑_m w_m$.
* `nadarayaWatson_eq_centerMass`: it is Mathlib's `Finset.centerMass` over all
  indices.
* `sum_softmax_smul_eq_nadarayaWatson`: a softmax-weighted sum is the
  Nadaraya–Watson estimate with weights $e^{x_j}$.
* `gaussianKernel_norm_sub_of_mem_sphere`: on the unit sphere, the Gaussian
  kernel at bandwidth $2/β$ is $e^{-β}$ times the exponential kernel.
* `softmax_attention_eq_nadaraya_watson`: softmax attention is the
  Nadaraya–Watson smoother with the exponential kernel, and, on the unit
  sphere, with the Gaussian kernel at bandwidth $2/β$.

## References

* Y.-H. H. Tsai, S. Bai, M. Yamada, L.-P. Morency, and R. Salakhutdinov,
  *Transformer dissection: an unified understanding for transformer's
  attention via the lens of kernel*, EMNLP-IJCNLP 2019, §2.2.
  <https://aclanthology.org/D19-1443/>
* L. Collins, A. Parulekar, A. Mokhtari, S. Sanghavi, and S. Shakkottai,
  *In-context learning with transformers: softmax attention adapts to function
  Lipschitzness*, NeurIPS 2024, §2 and Appendix B.1.
  <https://doi.org/10.52202/079017-2942>
-/

@[expose] public section

namespace Cslib.MachineLearning.Attention.NadarayaWatson

/-- Gaussian kernel $K(r) = e^{-r^2/h}$ with bandwidth $h$; the formula is Gaussian for
$h > 0$. At $h = 0$ it equals $1$, since Lean's division gives $x / 0 = 0$. -/
noncomputable def gaussianKernel (h r : ℝ) : ℝ := Real.exp (-(r ^ 2) / h)

/-- Exponential kernel $K(q, k) = e^{β⟨q, k⟩}$ with inverse temperature $β$. -/
noncomputable def exponentialKernel {dk : ℕ} (β : ℝ)
    (q k : EuclideanSpace ℝ (Fin dk)) : ℝ :=
  Real.exp (β * inner ℝ q k)

/-- Nadaraya–Watson kernel smoother: the $w$-weighted average of the values
$v$, that is $(∑ j, w j • v j) / ∑ m, w m$. When the total weight $∑ m, w m$ is $0$, the
estimate is $0$, since Lean's inverse gives $0⁻¹ = 0$. -/
noncomputable def nadarayaWatson {ι : Type*} [Fintype ι] {dv : ℕ} (w : ι → ℝ)
    (v : ι → Fin dv → ℝ) : Fin dv → ℝ :=
  (∑ m, w m)⁻¹ • ∑ j, w j • v j

/-- The Nadaraya–Watson estimate is Mathlib's center of mass `Finset.centerMass` of the
values $v$ with weights $w$ over all indices. -/
theorem nadarayaWatson_eq_centerMass {ι : Type*} [Fintype ι] {dv : ℕ} (w : ι → ℝ)
    (v : ι → Fin dv → ℝ) :
    nadarayaWatson w v = Finset.univ.centerMass w v :=
  rfl

/-- A softmax-weighted sum of values $v_j$ is the Nadaraya–Watson estimate with weights
$e^{x_j}$: $∑_j \operatorname{softmax}(x)_j v_j = (∑_j e^{x_j} v_j) / ∑_m e^{x_m}$. This includes
the empty index type, where both sides are $0$. -/
theorem sum_softmax_smul_eq_nadarayaWatson {ι : Type*} [Fintype ι] {dv : ℕ} (x : ι → ℝ)
    (v : ι → Fin dv → ℝ) :
    ∑ j, Cslib.MachineLearning.softmax x j • v j
      = nadarayaWatson (fun j => Real.exp (x j)) v := by
  simp only [Cslib.MachineLearning.softmax, Real.softmax, nadarayaWatson, Finset.smul_sum,
    smul_smul, div_eq_inv_mul]

/-- For $q$ and $k$ on the unit sphere, the Gaussian kernel at bandwidth $2/β$ applied to
$‖q - k‖$ is $e^{-β}$ times the exponential kernel $e^{β⟨q, k⟩}$. This holds for every real
$β$: at $β = 0$ both sides are $1$, since Lean's division gives $2 / 0 = 0$. -/
theorem gaussianKernel_norm_sub_of_mem_sphere {dk : ℕ} (β : ℝ)
    {q k : EuclideanSpace ℝ (Fin dk)} (hq : q ∈ Metric.sphere 0 1)
    (hk : k ∈ Metric.sphere 0 1) :
    gaussianKernel (2 / β) ‖q - k‖ = Real.exp (-β) * exponentialKernel β q k := by
  unfold gaussianKernel exponentialKernel
  rw [← Real.exp_add, norm_sub_sq_real, mem_sphere_zero_iff_norm.1 hq,
    mem_sphere_zero_iff_norm.1 hk]
  congr 1
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  · field_simp
    ring

/-- **Softmax self-attention is a Nadaraya–Watson kernel smoother.** Let $n,d_k,d_v ≥ 1$ be
integers. For a query $q$ and $n$ keys in $ℝ^{d_k}$, values in $ℝ^{d_v}$, and inverse temperature
$β > 0$, the $β$-softmax-weighted sum of the values $v_j$ equals the Nadaraya–Watson estimator with
the exponential kernel $K(q, k) = e^{β⟨q, k⟩}$. When $q$ and the $k_j$ lie on the unit sphere, this
further equals the Nadaraya–Watson estimator with Gaussian kernel $K(r) = e^{-r^2/h}$ at bandwidth
$h = 2/β$ applied to the distances $‖q - k_j‖$. For standard scaled dot-product attention
$β = 1 / √d_k$.

The hypotheses `_hn`, `_hdk`, `_hdv` and `_hβ` describe the usual finite-dimensional,
positive-temperature setting. The identities do not need them: the proof uses finite sums and
Lean's totalized division.

Source: Tsai et al., EMNLP-IJCNLP 2019, §2.2, Definition 1 and Eq. (2) (normalised exponential
attention). <https://aclanthology.org/D19-1443/>

Source: Collins et al., NeurIPS 2024, §2 and Appendix B.1, Eqs. (9)–(10) (Gaussian smoothing of
scalar responses). <https://doi.org/10.52202/079017-2942>

The specialization to an arbitrary inverse temperature $β$ and the Gaussian identity for
vector-valued responses are derived here. -/
theorem softmax_attention_eq_nadaraya_watson
    {n dk dv : ℕ} (_hn : 1 ≤ n) (_hdk : 1 ≤ dk) (_hdv : 1 ≤ dv)
    (β : ℝ) (_hβ : 0 < β)
    (q : EuclideanSpace ℝ (Fin dk)) (k : Fin n → EuclideanSpace ℝ (Fin dk))
    (v : Fin n → Fin dv → ℝ) :
    (∑ j, Cslib.MachineLearning.softmax (fun j => β * inner ℝ q (k j)) j • v j
      = nadarayaWatson (fun j => exponentialKernel β q (k j)) v)
    ∧ ((hq : q ∈ Metric.sphere 0 1) → (hk : ∀ j, k j ∈ Metric.sphere 0 1) →
      ∑ j, Cslib.MachineLearning.softmax (fun j => β * inner ℝ q (k j)) j • v j
        = nadarayaWatson (fun j => gaussianKernel (2 / β) ‖q - k j‖) v) := by
  refine ⟨sum_softmax_smul_eq_nadarayaWatson _ v, fun hq hk => ?_⟩
  have hK : (fun j => gaussianKernel (2 / β) ‖q - k j‖)
      = Real.exp (-β) • fun j => exponentialKernel β q (k j) :=
    funext fun j => gaussianKernel_norm_sub_of_mem_sphere β hq (hk j)
  rw [hK, nadarayaWatson_eq_centerMass, Finset.centerMass_smul_left (hc := (Real.exp_pos (-β)).ne')]
  exact sum_softmax_smul_eq_nadarayaWatson _ v

end Cslib.MachineLearning.Attention.NadarayaWatson
