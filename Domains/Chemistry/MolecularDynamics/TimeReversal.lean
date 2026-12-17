/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.MolecularDynamics.ClampedNuclei
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Time reversal of electrons with spin

The time-reversal map of $N$ electrons with spin $\frac12$: complex conjugation followed by the
spin matrix $\mathrm i\sigma_y$ on each electron.

## Conventions

* Spin label $0$ is spin up and $1$ is spin down.
* The map is written pointwise, on functions of positions and spins.

## References

* M. Loss, T. Miyao and H. Spohn, *Kramers degeneracy theorem in nonrelativistic QED*, Letters
  in Mathematical Physics 89 (2009), 21–31, §2.3, the Pauli matrices and the involution on the
  space with spin; numbers from arXiv:0809.4471v1; https://doi.org/10.1007/s11005-009-0313-8.
* M. J. Klein, *On a Degeneracy Theorem of Kramers*, American Journal of Physics 20 (1952),
  65–71, abstract, read through OpenAlex; https://doi.org/10.1119/1.1933118.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.MolecularDynamics

/-- The real matrix $\mathrm i\sigma_y$ with rows $(0, 1)$ and $(-1, 0)$, in the basis with
spin up first.

Source: M. Loss, T. Miyao and H. Spohn, *Kramers degeneracy theorem in nonrelativistic QED*,
Letters in Mathematical Physics 89 (2009), 21–31, §2.3, the Pauli matrix $\sigma_2$, of which
this is $\mathrm i$ times; numbers from arXiv:0809.4471v1;
https://doi.org/10.1007/s11005-009-0313-8. -/
def timeReversalSpinMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- The time reversal of a function $\psi(x; s)$ of the positions and spins of $N$ electrons:
$(\Theta\psi)(x; s) = \sum_{s'} \big(\prod_{i} (\mathrm i\sigma_y)_{s_i s'_i}\big)
\overline{\psi(x; s')}$, that is, $(\mathrm i\sigma_y)^{\otimes N}$ applied to the complex
conjugate of $\psi$.

Source: M. J. Klein, *On a Degeneracy Theorem of Kramers*, American Journal of Physics 20
(1952), 65–71, abstract, read through OpenAlex, which relates the degeneracy to Wigner's
time-reversal operation; https://doi.org/10.1119/1.1933118. The abstract does not give the
explicit form above. -/
def timeReversalPointwise {N : ℕ} (ψ : ElectronConfig N × SpinConfig N → ℂ)
    (z : ElectronConfig N × SpinConfig N) : ℂ :=
  ∑ s' : SpinConfig N,
    ((∏ i, timeReversalSpinMatrix (z.2 i) (s' i) : ℝ) : ℂ) * starRingEnd ℂ (ψ (z.1, s'))

end Domains.Chemistry.MolecularDynamics
