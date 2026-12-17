/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Hückel model of conjugated molecules

Data of the Hückel molecular orbital model used by the statements of spectral molecular graph
theory: the parity sign of a bipartition, orthonormal eigendecompositions of real matrices and
the spectral calculus they induce, the sign function, the occupation numbers and the
charge–bond-order matrix of a neutral molecule, the Hückel matrix with atom-dependent Coulomb
integrals, and the signed rings and orbital energies of Hückel and Möbius annulenes.

For a molecular graph with adjacency matrix $A$, the Hückel matrix is $\alpha I + \beta A$ with
$\beta < 0$, so an adjacency eigenvalue $\lambda > 0$ gives a bonding level $\alpha + \lambda\beta$
below $\alpha$, $\lambda = 0$ a nonbonding level and $\lambda < 0$ an antibonding level.

## References

* [I. Gutman and O. E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986 (Ch. 5, Eqs. (1)–(7), p. 42; Ch. 12, §12.1, Eqs. (1)–(4), p. 135)](https://doi.org/10.1007/978-3-642-70982-1)
* [X. Li, Y. Shi and I. Gutman, *Graph Energy*, Springer, 2012 (§1.1, pp. 1–2)](https://doi.org/10.1007/978-1-4614-4220-2)
-/

@[expose] public section

namespace Domains.Chemistry.SpectralMolecularGraphTheory

open Matrix

open Classical in
/-- **Parity sign of a set of vertices.** For a set $S$ of vertices, the sign $\varepsilon_v = 1$
for $v \in S$ and $\varepsilon_v = -1$ for $v \notin S$. When $S$ is one part of a bipartition of
an alternant hydrocarbon, this is the sign of its starring.

Source: derived here. -/
noncomputable def partSign {V : Type*} (S : Set V) (v : V) : ℝ :=
  if v ∈ S then 1 else -1

/-- **Orthonormal eigendecomposition.** For real square matrices $A$ and $U$ indexed by the same
finite set and real numbers $\mu_i$: $U$ is orthogonal and
$A = U \operatorname{diag}(\mu) U^{\top}$. The columns of $U$ then form an orthonormal basis of
eigenvectors of $A$ (in the Hückel model, $U_{ri}$ is the coefficient of orbital $i$ on atom
$r$), and $\mu_i$ is the eigenvalue of column $i$. Every real symmetric matrix has such
decompositions; within an eigenspace of dimension at least $2$ the basis is arbitrary, so
statements quantified over all decompositions do not depend on it.

Source: derived here. -/
def IsOrthonormalEigendecomposition {V : Type*} [Fintype V] [DecidableEq V]
    (A U : Matrix V V ℝ) (μ : V → ℝ) : Prop :=
  U ∈ Matrix.orthogonalGroup V ℝ ∧ A = U * Matrix.diagonal μ * Uᵀ

/-- **Spectral calculus.** For a real square matrix $U$, real numbers $\mu_i$ and a function
$f \colon \mathbb{R} \to \mathbb{R}$, the matrix $U \operatorname{diag}(f(\mu_i)) U^{\top}$. When
$U$ and $\mu$ form an orthonormal eigendecomposition of $A$, this is $f(A)$, which does not depend
on the decomposition; for the indicator function of a set of eigenvalues it is the orthogonal
projection onto the sum of their eigenspaces.

Source: derived here. -/
def spectralCalculus {V : Type*} [Fintype V] [DecidableEq V] (U : Matrix V V ℝ) (μ : V → ℝ)
    (f : ℝ → ℝ) : Matrix V V ℝ :=
  U * Matrix.diagonal (fun i => f (μ i)) * Uᵀ

/-- **Sign function.** The sign $\operatorname{sgn} t$ of a real number $t$: $1$ for $t > 0$, $0$
for $t = 0$ and $-1$ for $t < 0$.

Source: derived here. -/
noncomputable def realSign (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then -1 else 0

/-- **Hückel occupation numbers of a neutral molecule.** The number of electrons in an orbital
whose adjacency eigenvalue is $\lambda$, that is, whose energy is $\alpha + \lambda\beta$ with
$\beta < 0$: $2$ for a bonding orbital ($\lambda > 0$), $1$ for a nonbonding orbital
($\lambda = 0$; one electron in each orbital of a chosen orthonormal basis of the nonbonding
space) and $0$ for an antibonding orbital ($\lambda < 0$).

Source: [X. Li, Y. Shi and I. Gutman, *Graph Energy*, Springer, 2012 (§1.1, p. 2)](https://doi.org/10.1007/978-1-4614-4220-2),
for the occupation numbers $2$ on positive and $0$ on negative eigenvalues; the value $1$ at $0$
is chosen here. -/
noncomputable def huckelOccupation (t : ℝ) : ℝ :=
  if 0 < t then 2 else if t = 0 then 1 else 0

/-- **Charge–bond-order matrix.** For a real square matrix $U$ and real numbers $\mu_i$, the
matrix $P = U \operatorname{diag}(n_i) U^{\top}$, that is $P_{rs} = \sum_i n_i U_{ri} U_{si}$,
where $n_i$ is the Hückel occupation number of $\mu_i$ ($2$, $1$ or $0$ as $\mu_i$ is positive,
zero or negative). For an orthonormal eigendecomposition of an adjacency matrix it equals
$2P_+ + P_0$, where $P_+$ and $P_0$ are the orthogonal projections onto the sums of the
eigenspaces with positive and with zero eigenvalue; its diagonal entries are the
$\pi$-electron charges $q_r$ and its off-diagonal entries the bond orders $p_{rs}$.

Source: derived here. -/
noncomputable def chargeBondOrderMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix V V ℝ) (μ : V → ℝ) : Matrix V V ℝ :=
  spectralCalculus U μ huckelOccupation

/-- **Hückel matrix with atom-dependent Coulomb integrals.** For a real square matrix $A$, a real
number $\beta$ and real numbers $\alpha_v$, the matrix $\operatorname{diag}(\alpha) + \beta A$.
For an adjacency matrix $A$ this is the Hückel matrix with Coulomb integral $\alpha_v$ on atom
$v$ and resonance integral $\beta$ on every bond.

Source: [I. Gutman and O. E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986 (Ch. 5, Eqs. (3), (4), (6) and (7), p. 42)](https://doi.org/10.1007/978-3-642-70982-1). -/
def coulombVariedHuckelMatrix {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (β : ℝ) (α : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal α + β • A

/-- **Signed adjacency matrix of a ring.** For $N$ atoms numbered $0, \dots, N - 1$ around a ring
and real bond signs $\sigma_0, \dots, \sigma_{N-1}$, the $N \times N$ matrix whose entries at
positions $(k, k + 1 \bmod N)$ and $(k + 1 \bmod N, k)$ equal $\sigma_k$, all other entries being
$0$. For $N \ge 3$ these $2N$ positions are distinct and off the diagonal; for $N \le 2$, where
two rules can name one position, the entry at $(r, s)$ with $s = r + 1 \bmod N$ is $\sigma_r$.

Source: E. Heilbronner, [*Hückel molecular orbitals of Möbius-type conformations of annulenes*, Tetrahedron Lett. 5(29) (1964) 1923–1928](https://doi.org/10.1016/s0040-4039(01)89474-0) (not read; unverified). -/
def signedRingAdj (N : ℕ) (σ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r s =>
    if s.val = (r.val + 1) % N then σ r else if r.val = (s.val + 1) % N then σ s else 0

/-- **Bond signs of the Hückel ring.** Every one of the $N$ bond signs equals $1$.

Source: E. Heilbronner, [*Hückel molecular orbitals of Möbius-type conformations of annulenes*, Tetrahedron Lett. 5(29) (1964) 1923–1928](https://doi.org/10.1016/s0040-4039(01)89474-0) (not read; unverified). -/
def huckelRingSign (N : ℕ) : Fin N → ℝ := fun _ => 1

/-- **Bond signs of the Möbius ring.** The bond from atom $N - 1$ back to atom $0$ has sign $-1$
and every other bond has sign $1$.

Source: E. Heilbronner, [*Hückel molecular orbitals of Möbius-type conformations of annulenes*, Tetrahedron Lett. 5(29) (1964) 1923–1928](https://doi.org/10.1016/s0040-4039(01)89474-0) (not read; unverified). -/
def mobiusRingSign (N : ℕ) : Fin N → ℝ := fun k => if k.val = N - 1 then -1 else 1

/-- **Orbital energies of the Hückel ring.** The numbers $\alpha + 2\beta\cos(2\pi k / N)$ for
$k = 0, \dots, N - 1$.

Source: E. Heilbronner, [*Hückel molecular orbitals of Möbius-type conformations of annulenes*, Tetrahedron Lett. 5(29) (1964) 1923–1928](https://doi.org/10.1016/s0040-4039(01)89474-0) (not read; unverified). -/
noncomputable def huckelRingEnergy (α β : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  α + 2 * β * Real.cos (2 * Real.pi * (k.val : ℝ) / (N : ℝ))

/-- **Orbital energies of the Möbius ring.** The numbers $\alpha + 2\beta\cos((2k + 1)\pi / N)$
for $k = 0, \dots, N - 1$.

Source: E. Heilbronner, [*Hückel molecular orbitals of Möbius-type conformations of annulenes*, Tetrahedron Lett. 5(29) (1964) 1923–1928](https://doi.org/10.1016/s0040-4039(01)89474-0) (not read; unverified). -/
noncomputable def mobiusRingEnergy (α β : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  α + 2 * β * Real.cos ((2 * (k.val : ℝ) + 1) * Real.pi / (N : ℝ))

end Domains.Chemistry.SpectralMolecularGraphTheory
