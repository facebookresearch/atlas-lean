/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The $ABC$ decomposition of a special unitary matrix — wishlist
This file records the $ABC$ decomposition of a special unitary matrix as a `theorem_wanted`
declaration.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.QuantumInformation.Finite.SingleQubitEuler

@[expose] public section

namespace MathlibExt.QuantumInformation.ABCDecompositionWanted

open MathlibExt.QuantumInformation.SingleQubitEuler

/-- **The $ABC$ decomposition of a special unitary matrix.** For every complex $2 \times 2$
matrix $W$ in the special unitary group $\mathrm{SU}(2)$ there are matrices $A, B, C$ in
$\mathrm{SU}(2)$ with $A B C = I$ and $A X B X C = W$, where $X$ is the Pauli bit-flip matrix
$\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ (`bitFlip`). Explicitly, if $W = R_z(\alpha)
R_y(\theta) R_z(\beta)$ then one may take $A = R_z(\alpha) R_y(\theta/2)$, $B = R_y(-\theta/2)
R_z(-(\alpha+\beta)/2)$ and $C = R_z((\beta-\alpha)/2)$, where $R_y$ and $R_z$ are `rotationY`
and `rotationZ`.

Source: A. Barenco, C. H. Bennett, R. Cleve, D. P. DiVincenzo, N. Margolus, P. Shor,
T. Sleator, J. Smolin and H. Weinfurter, *Elementary gates for quantum computation*,
Phys. Rev. A 52 (1995), 3457–3467, arXiv:quant-ph/9503016, Section 4, Lemma 4.3 and its
proof. -/
public theorem_wanted abc_decomposition :
    (∀ W : Matrix (Fin 2) (Fin 2) ℂ, W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      ∃ A B C : Matrix (Fin 2) (Fin 2) ℂ,
        A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        B ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        C ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        A * B * C = 1 ∧
        A * bitFlip * B * bitFlip * C = W) ∧
    (∀ (W : Matrix (Fin 2) (Fin 2) ℂ) (α θ β : ℝ),
      W = rotationZ α * rotationY θ * rotationZ β →
        let A := rotationZ α * rotationY (θ / 2)
        let B := rotationY (-θ / 2) * rotationZ (-(α + β) / 2)
        let C := rotationZ ((β - α) / 2)
        A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        B ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        C ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        A * B * C = 1 ∧
        A * bitFlip * B * bitFlip * C = W)

end MathlibExt.QuantumInformation.ABCDecompositionWanted
