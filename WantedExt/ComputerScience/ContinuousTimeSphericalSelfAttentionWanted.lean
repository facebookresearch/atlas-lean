/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Attention

noncomputable def sphericalMatrixVector {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Matrix.mulVec M (WithLp.ofLp x))

noncomputable def sphericalTangentProjection {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y - inner ℝ x y • x

noncomputable def sphericalPartitionFunction {d n : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) : ℝ :=
  ∑ k, Real.exp (β * inner ℝ (sphericalMatrixVector Q (x i))
    (sphericalMatrixVector K (x k)))

noncomputable def sphericalAttentionWeights {d n : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) : ℝ :=
  Cslib.MachineLearning.softmax (fun k => β * inner ℝ
    (sphericalMatrixVector Q (x i)) (sphericalMatrixVector K (x k))) j

theorem sphericalMatrixVector_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    sphericalMatrixVector (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
  simp [sphericalMatrixVector]

theorem sphericalTangentProjection_inner {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    (hx : ‖x‖ = 1) : inner ℝ x (sphericalTangentProjection x y) = 0 := by
  simp [sphericalTangentProjection, inner_sub_right, inner_smul_right, hx]

theorem sphericalPartitionFunction_pos {d n : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) : 0 < sphericalPartitionFunction β Q K x i := by
  let : Nonempty (Fin n) := ⟨i⟩
  exact Real.sum_exp_pos _

theorem sphericalAttentionWeights_eq {d n : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) : sphericalAttentionWeights β Q K x i j =
      Real.exp (β * inner ℝ (sphericalMatrixVector Q (x i))
        (sphericalMatrixVector K (x j))) / sphericalPartitionFunction β Q K x i :=
  rfl

theorem sum_sphericalAttentionWeights {d n : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) : ∑ j, sphericalAttentionWeights β Q K x i j = 1 := by
  let : Nonempty (Fin n) := ⟨i⟩
  exact Cslib.MachineLearning.sum_softmax _

theorem attn_eq_sphericalAttentionSum {d n : ℕ} [NeZero d] (β : ℝ)
    (Q K V : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) :
    WithLp.toLp 2 (attn (fun j => WithLp.ofLp (x j))
      ((β * Real.sqrt (d : ℝ)) • Q.transpose) K.transpose V.transpose i) =
      ∑ j, sphericalAttentionWeights β Q K x i j • sphericalMatrixVector V (x j) := by
  have hs : Real.sqrt (d : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (NeZero.pos d))
  have hw : ∀ j, attentionWeights (fun j => WithLp.ofLp (x j))
      ((β * Real.sqrt (d : ℝ)) • Q.transpose) K.transpose i j =
      sphericalAttentionWeights β Q K x i j := by
    intro j
    unfold attentionWeights sphericalAttentionWeights
    congr 1
    funext k
    rw [Matrix.vecMul_smul, Matrix.vecMul_transpose, Matrix.vecMul_transpose,
      smul_dotProduct]
    simp only [smul_eq_mul, sphericalMatrixVector, PiLp.inner_apply,
      Real.inner_apply, dotProduct]
    field_simp
  simp only [attn, WithLp.toLp_sum, WithLp.toLp_smul, hw, Matrix.vecMul_transpose]
  rfl

/-- **Continuous-time spherical self-attention ODE.** For integers $d,n ≥ 2$,
inverse temperature $β ≥ 0$ and real $d × d$ matrices $Q,K,V$, this is the pair
of trajectory predicates for SA (`normalized = true`) and USA (`normalized = false`).
On a time domain $s ⊆ ℝ$, a trajectory $x : ℝ → (ℝ^d)^n$ satisfies the chosen
ODE exactly when $‖x_i(t)‖_2 = 1$ for every $t ∈ s$ and $i$, and its derivative
within $s$ satisfies
$$\dot x_i(t) = P_{x_i(t)^\perp}\Bigl(\sum_j A_{ij}(x(t)) Vx_j(t)\Bigr)$$
for SA, or
$$\dot x_i(t) = P_{x_i(t)^\perp}\Bigl(n^{-1}\sum_j
 e^{β⟨Qx_i(t),Kx_j(t)⟩} Vx_j(t)\Bigr)$$
for USA. Here $P_{u^\perp}(y)=y-⟨u,y⟩u$,
$Z_{β,i}(x)=\sum_k e^{β⟨Qx_i,Kx_k⟩}$ and
$A_{ij}(x)=e^{β⟨Qx_i,Kx_j⟩}/Z_{β,i}(x)$, using the prerequisite softmax.
The identity-parameter case is the exact instance $Q=K=V=I_d$.
Time derivatives are `HasDerivWithinAt` on the specified domain, including
one-sided derivatives at endpoints of time intervals.

Sources: B. Geshkovski, C. Letrouit, Y. Polyanskiy and P. Rigollet,
*A mathematical perspective on transformers*, Bulletin of the American
Mathematical Society 62(3) (2025), 427–479, §§2.2 and 3.3,
https://doi.org/10.1090/bull/1863; the same authors,
*The emergence of clusters in self-attention dynamics*, Advances in Neural
Information Processing Systems 36 (NeurIPS 2023), §2,
https://proceedings.neurips.cc/paper_files/paper/2023/hash/b2b3e1d9840eba17ad9bbf073e009afe-Abstract-Conference.html. -/
def_wanted continuousTimeSphericalSelfAttentionODE {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (β : ℝ) (hβ : 0 ≤ β) (Q K V : Matrix (Fin d) (Fin d) ℝ) :
    {ODE : Bool → Set ℝ → (ℝ → Fin n → EuclideanSpace ℝ (Fin d)) → Prop //
      ∀ (normalized : Bool) (s : Set ℝ) (x : ℝ → Fin n → EuclideanSpace ℝ (Fin d)),
        ODE normalized s x ↔
          (∀ t ∈ s, ∀ i, ‖x t i‖ = 1) ∧
          ∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ => x τ i)
            (sphericalTangentProjection (x t i)
              (if normalized then
                ∑ j, sphericalAttentionWeights β Q K (x t) i j •
                  sphericalMatrixVector V (x t j)
              else
                (n : ℝ)⁻¹ • ∑ j,
                  Real.exp (β * inner ℝ (sphericalMatrixVector Q (x t i))
                    (sphericalMatrixVector K (x t j))) • sphericalMatrixVector V (x t j)))
            s t}

end Cslib.MachineLearning.Attention
