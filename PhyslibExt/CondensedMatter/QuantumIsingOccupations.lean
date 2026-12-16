/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingBogoliubov
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Tactic.NoncommRing

/-!
# Canonical occupation projectors of the quantum Ising chain

## i. Overview

The Bogoliubov operators act on the original finite-qubit computational basis.
Products of their number and vacancy projections give all canonical occupation
states. Canonical Majorana flips provide the exact trace calculation, including
zero energies, exceptional momenta and arbitrary signed coupling and field.

## ii. Main results

* `number_commute`: the canonical number projections commute.
* `modeFlip_number`: a canonical flip exchanges occupancy and vacancy.
* `occupationProjector_trace`: fixing a mode halves the matrix trace.
* `occupationProjector_full_rank`: each full configuration has a one-dimensional range.
* `occupationProjector_orthogonal`, `occupationProjector_sum`: the configurations give
  mutually orthogonal projections resolving the identity of the qubit space.
* `bogoliubovHamiltonian_occupationProjector`, `bogoliubovHamiltonian_spectral_resolution`:
  the canonical Hamiltonian has the complete rank-one occupation resolution.

Equal occupation energies are retained as distinct configuration projections.
Both boundary choices act on the same original qubit space. Selecting their
physical spin parity configurations and deriving the spin thermal trace are
further results; the unrestricted canonical spectra are not combined here.

## iii. Table of contents

* A. number projections and canonical Majorana flips.
* B. Selected occupations and joint projection traces.
* C. Orthogonality, rank and resolution of the identity.
* D. The canonical many-body energy resolution.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (62)–(64), p. 15;
physical parity and thermal traces, (280)–(291), pp. 66–67)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingOccupations

open QuantumIsingJordanWigner QuantumIsingBogoliubov

variable {N : ℕ} [NeZero N]

/-! ## A. number projections and canonical Majorana flips -/

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

Define the canonical occupation projection $n_k$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def number (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  (bogoliubovAnnihilation J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

Define the vacancy projection $v^{\rm vac}_k=I-n_k$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def vacancy (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  1 - number J h odd k

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

Define the canonical flip $F_k=\gamma_k+\gamma_k^\dagger$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def modeFlip (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  bogoliubovAnnihilation J h odd k + (bogoliubovAnnihilation J h odd k).conjTranspose

private lemma creation_nilpotent (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (bogoliubovAnnihilation J h odd k).conjTranspose *
      (bogoliubovAnnihilation J h odd k).conjTranspose = 0 := by
  have hc := congrArg Matrix.conjTranspose (bogoliubov_nilpotent J h odd k)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] using hc

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every cyclic $k$, $n_k^2=n_k$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem number_idempotent (J h : ℝ) (odd : Bool) (k : ZMod N) :
    number J h odd k * number J h odd k = number J h odd k := by
  let c := bogoliubovAnnihilation J h odd k
  have hc : c * c.conjTranspose = 1 - c.conjTranspose * c :=
    eq_sub_of_add_eq (bogoliubov_car J h odd k)
  calc
    _ = c.conjTranspose * (c * c.conjTranspose) * c := by
      dsimp [number, c]
      noncomm_ring
    _ = c.conjTranspose * (1 - c.conjTranspose * c) * c := by rw [hc]
    _ = c.conjTranspose * c - (c.conjTranspose * c.conjTranspose) * (c * c) := by
      noncomm_ring
    _ = number J h odd k := by
      rw [show c * c = 0 from bogoliubov_nilpotent J h odd k]
      simp [number, c]

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every cyclic $k$, $n_k^\dagger=n_k$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem number_hermitian (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (number J h odd k).conjTranspose = number J h odd k := by
  simp only [number, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/- The canonical flip is Hermitian. -/
private lemma modeFlip_hermitian (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (modeFlip J h odd k).conjTranspose = modeFlip J h odd k := by
  simp only [modeFlip, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every cyclic $k$, $F_k^2=I$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem modeFlip_involution (J h : ℝ) (odd : Bool) (k : ZMod N) :
    modeFlip J h odd k * modeFlip J h odd k = 1 := by
  let c := bogoliubovAnnihilation J h odd k
  calc
    _ = c * c + c.conjTranspose * c.conjTranspose +
        (c * c.conjTranspose + c.conjTranspose * c) := by
      dsimp [modeFlip, c]
      noncomm_ring
    _ = 1 := by
      rw [show c * c = 0 from bogoliubov_nilpotent J h odd k,
        show c.conjTranspose * c.conjTranspose = 0 from creation_nilpotent J h odd k,
        show c * c.conjTranspose + c.conjTranspose * c = 1 from bogoliubov_car J h odd k]
      simp


private lemma commute_two_of_anticommute {A : Type*} [Ring A] (a b c : A)
    (hab : a * b = -(b * a)) (hac : a * c = -(c * a)) :
    Commute a (b * c) := by
  change a * (b * c) = (b * c) * a
  calc
    _ = (a * b) * c := by noncomm_ring
    _ = -(b * a) * c := by rw [hab]
    _ = -b * (a * c) := by noncomm_ring
    _ = -b * -(c * a) := by rw [hac]
    _ = (b * c) * a := by noncomm_ring

private lemma annihilation_number_commute (J h : ℝ) (odd : Bool) (k l : ZMod N)
    (hkl : k ≠ l) : Commute (bogoliubovAnnihilation J h odd k) (number J h odd l) := by
  apply commute_two_of_anticommute
  · apply eq_neg_iff_add_eq_zero.mpr
    simpa only [hkl, ite_false] using bogoliubov_all_car J h odd k l
  · exact eq_neg_iff_add_eq_zero.mpr (bogoliubov_all_anticommute J h odd k l)

private lemma creation_number_commute (J h : ℝ) (odd : Bool) (k l : ZMod N)
    (hkl : k ≠ l) :
    Commute (bogoliubovAnnihilation J h odd k).conjTranspose (number J h odd l) := by
  apply commute_two_of_anticommute
  · exact eq_neg_iff_add_eq_zero.mpr (bogoliubov_all_creation_car J h odd k l)
  · apply eq_neg_iff_add_eq_zero.mpr
    simpa only [hkl.symm, ite_false, add_comm] using bogoliubov_all_car J h odd l k

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For all cyclic $k,l$, $n_kn_l=n_ln_k$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem number_commute (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    Commute (number J h odd k) (number J h odd l) := by
  by_cases hkl : k = l
  · subst l
    exact Commute.refl _
  · exact (creation_number_commute J h odd k l hkl).mul_left
      (annihilation_number_commute J h odd k l hkl)

/- A mode flip preserves every other occupation. -/
private lemma modeFlip_number_commute (J h : ℝ) (odd : Bool) (k l : ZMod N)
    (hkl : k ≠ l) : Commute (modeFlip J h odd k) (number J h odd l) :=
  (annihilation_number_commute J h odd k l hkl).add_left
    (creation_number_commute J h odd k l hkl)

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every cyclic $k$, $F_kn_k=(I-n_k)F_k$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem modeFlip_number (J h : ℝ) (odd : Bool) (k : ZMod N) :
    modeFlip J h odd k * number J h odd k =
      vacancy J h odd k * modeFlip J h odd k := by
  let c := bogoliubovAnnihilation J h odd k
  have hc : c * c.conjTranspose = 1 - c.conjTranspose * c :=
    eq_sub_of_add_eq (bogoliubov_car J h odd k)
  have ha := creation_nilpotent J h odd k
  have hn := bogoliubov_nilpotent J h odd k
  change (c + c.conjTranspose) * (c.conjTranspose * c) =
    (1 - c.conjTranspose * c) * (c + c.conjTranspose)
  calc
    _ = (c * c.conjTranspose) * c + (c.conjTranspose * c.conjTranspose) * c := by
      noncomm_ring
    _ = c := by
      rw [hc, show c.conjTranspose * c.conjTranspose = 0 from ha]
      rw [sub_mul, one_mul, Matrix.mul_assoc,
        show c * c = 0 from hn, mul_zero, sub_zero, zero_mul, add_zero]
    _ = _ := by
      symm
      calc
        _ = c + c.conjTranspose - c.conjTranspose * (c * c) -
            (c.conjTranspose * c) * c.conjTranspose := by noncomm_ring
        _ = c + c.conjTranspose - (c.conjTranspose * c) * c.conjTranspose := by
          rw [show c * c = 0 from hn]
          simp
        _ = c + c.conjTranspose - c.conjTranspose * (1 - c.conjTranspose * c) := by
          rw [Matrix.mul_assoc, hc]
        _ = c + (c.conjTranspose * c.conjTranspose) * c := by noncomm_ring
        _ = c := by rw [show c.conjTranspose * c.conjTranspose = 0 from ha]; simp

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every cyclic $k$ and matrix $A$ on $\mathcal H_N$,
$\operatorname{tr}(F_kAF_k)=\operatorname{tr}A$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma trace_modeFlip_conjugation (J h : ℝ) (odd : Bool) (k : ZMod N) (X : Operator N) :
    Matrix.trace (modeFlip J h odd k * X * modeFlip J h odd k) = Matrix.trace X := by
  rw [Matrix.trace_mul_cycle, modeFlip_involution, one_mul]


/-! ## B. Selected occupations and joint projection traces -/

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For a cyclic label $k$ and bit $b\in\{0,1\}$, define the selected projection $S_k(b)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def selected (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) : Operator N :=
  if b then number J h odd k else vacancy J h odd k

/- Every choice is an idempotent projection. -/
private lemma selected_idempotent (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    selected J h odd k b * selected J h odd k b = selected J h odd k b := by
  cases b
  · change (1 - number J h odd k) * (1 - number J h odd k) = 1 - number J h odd k
    calc
      _ = 1 - number J h odd k +
          (number J h odd k * number J h odd k - number J h odd k) := by noncomm_ring
      _ = _ := by rw [number_idempotent]; simp
  · exact number_idempotent J h odd k

/- Occupancy and vacancy exhaust the mode. -/
private lemma selected_add_complement (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    selected J h odd k b + selected J h odd k (!b) = 1 := by
  cases b <;> dsimp [selected, vacancy] <;> noncomm_ring

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For all cyclic $k,l$ and bits $b,c$, $S_k(b)S_l(c)=S_l(c)S_k(b)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma selected_commute (J h : ℝ) (odd : Bool) (k l : ZMod N) (b d : Bool) :
    Commute (selected J h odd k b) (selected J h odd l d) := by
  have hc := (number_commute J h odd k l).eq
  change selected J h odd k b * selected J h odd l d =
    selected J h odd l d * selected J h odd k b
  cases b <;> cases d <;> dsimp [selected, vacancy]
  · simp only [mul_sub, sub_mul, one_mul, mul_one]
    rw [hc]
    noncomm_ring
  · simp only [mul_sub, sub_mul, one_mul, mul_one]
    rw [hc]
  · simp only [mul_sub, sub_mul, one_mul, mul_one]
    rw [hc]
  · exact hc

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every cyclic $k$ and bit $b$, $F_kS_k(b)=S_k(1-b)F_k$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma modeFlip_selected (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    modeFlip J h odd k * selected J h odd k b =
      selected J h odd k (!b) * modeFlip J h odd k := by
  cases b
  · change modeFlip J h odd k * (1 - number J h odd k) =
      number J h odd k * modeFlip J h odd k
    calc
      _ = modeFlip J h odd k - modeFlip J h odd k * number J h odd k := by noncomm_ring
      _ = modeFlip J h odd k - vacancy J h odd k * modeFlip J h odd k := by
        rw [modeFlip_number]
      _ = _ := by dsimp [vacancy]; noncomm_ring
  · exact modeFlip_number J h odd k

/- A canonical flip commutes with the projections of every other mode. -/
private lemma modeFlip_selected_commute (J h : ℝ) (odd : Bool) (k l : ZMod N)
    (hkl : k ≠ l) (b : Bool) :
    Commute (modeFlip J h odd k) (selected J h odd l b) := by
  have hc := (modeFlip_number_commute J h odd k l hkl).eq
  cases b
  · change modeFlip J h odd k * (1 - number J h odd l) =
      (1 - number J h odd l) * modeFlip J h odd k
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    rw [hc]
  · exact modeFlip_number_commute J h odd k l hkl

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every subset $s$ and configuration $\sigma$, define the joint occupation projection
$E_{q,s}(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def occupationProjector (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) : Operator N :=
  s.noncommProd (fun k => selected J h odd k (config k))
    (fun k _ l _ _ => selected_commute J h odd k l (config k) (config l))

@[simp]
lemma occupationProjector_empty (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    occupationProjector J h odd ∅ config = 1 := by rfl

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

If $k\notin s$, then $E_{q,s\cup\{k\}}(\sigma)=S_k(\sigma_k)E_{q,s}(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma occupationProjector_insert (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (k : ZMod N) (hk : k ∉ s) (config : ZMod N → Bool) :
    occupationProjector J h odd (insert k s) config =
      selected J h odd k (config k) * occupationProjector J h odd s config := by
  exact Finset.noncommProd_insert_of_notMem _ _ _ _ hk

/- Each selected mode commutes with every joint projection. -/
private lemma selected_occupationProjector_commute (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (k : ZMod N) (b : Bool) (config : ZMod N → Bool) :
    Commute (selected J h odd k b) (occupationProjector J h odd s config) := by
  exact Finset.noncommProd_commute _ _ _ _
    (fun l _ => selected_commute J h odd k l b (config l))

/- A flip outside the selected subset preserves its joint projection. -/
private lemma modeFlip_occupationProjector_commute (J h : ℝ) (odd : Bool)
    (s : Finset (ZMod N)) (k : ZMod N) (hk : k ∉ s) (config : ZMod N → Bool) :
    Commute (modeFlip J h odd k) (occupationProjector J h odd s config) := by
  exact Finset.noncommProd_commute _ _ _ _
    (fun l hl => modeFlip_selected_commute J h odd k l
      (ne_of_mem_of_not_mem hl hk).symm (config l))

private lemma selected_trace_half (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool)
    (P : Operator N) (hP : Commute (modeFlip J h odd k) P) :
    Matrix.trace (selected J h odd k b * P) = Matrix.trace P / 2 := by
  have he : Matrix.trace (selected J h odd k b * P) =
      Matrix.trace (selected J h odd k (!b) * P) := by
    calc
      _ = Matrix.trace (modeFlip J h odd k *
          (selected J h odd k b * P) * modeFlip J h odd k) :=
        (trace_modeFlip_conjugation J h odd k _).symm
      _ = Matrix.trace (selected J h odd k (!b) * P) := by
        congr 1
        calc
          _ = (modeFlip J h odd k * selected J h odd k b) * P *
              modeFlip J h odd k := by noncomm_ring
          _ = (selected J h odd k (!b) * modeFlip J h odd k) * P *
              modeFlip J h odd k := by rw [modeFlip_selected]
          _ = selected J h odd k (!b) * (modeFlip J h odd k * P) *
              modeFlip J h odd k := by noncomm_ring
          _ = selected J h odd k (!b) * (P * modeFlip J h odd k) *
              modeFlip J h odd k := by rw [hP.eq]
          _ = selected J h odd k (!b) * P *
              (modeFlip J h odd k * modeFlip J h odd k) := by noncomm_ring
          _ = _ := by rw [modeFlip_involution, mul_one]
  have ht : Matrix.trace P = Matrix.trace (selected J h odd k b * P) +
      Matrix.trace (selected J h odd k (!b) * P) := by
    rw [← Matrix.trace_add, ← add_mul, selected_add_complement, one_mul]
  rw [← he] at ht
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
  calc
    _ = Matrix.trace (selected J h odd k b * P) +
        Matrix.trace (selected J h odd k b * P) := by ring
    _ = Matrix.trace P := ht.symm

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every subset $s$ and configuration $\sigma$,
$\operatorname{tr}E_{q,s}(\sigma)=\operatorname{tr}(I)/2^{|s|}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem occupationProjector_trace (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) :
    Matrix.trace (occupationProjector J h odd s config) =
      Matrix.trace (1 : Operator N) / (2 : ℂ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [occupationProjector_insert J h odd s k hk config,
      selected_trace_half J h odd k (config k) _
        (modeFlip_occupationProjector_commute J h odd s k hk config), ih,
      Finset.card_insert_of_notMem hk, pow_succ, div_div]

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every configuration $\sigma$, $\operatorname{tr}E_q(\sigma)=1$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem occupationProjector_full_trace (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    Matrix.trace (occupationProjector J h odd Finset.univ config) = 1 := by
  rw [occupationProjector_trace, Matrix.trace_one]
  simp [QuantumIsingJordanWigner.Basis, Nat.cast_pow]


/-! ## C. Orthogonality, rank and resolution of the identity -/

/- Each selected occupation is Hermitian. -/
private lemma selected_hermitian (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    (selected J h odd k b).conjTranspose = selected J h odd k b := by
  cases b
  · change (1 - number J h odd k).conjTranspose = 1 - number J h odd k
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, number_hermitian]
  · exact number_hermitian J h odd k

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every subset $s$ and configuration $\sigma$, $E_{q,s}(\sigma)^2=E_{q,s}(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem occupationProjector_idempotent (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) :
    occupationProjector J h odd s config * occupationProjector J h odd s config =
      occupationProjector J h odd s config := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [occupationProjector_insert J h odd s k hk config]
    let F := selected J h odd k (config k)
    let P := occupationProjector J h odd s config
    have hc : Commute F P := selected_occupationProjector_commute J h odd s k (config k) config
    change (F * P) * (F * P) = F * P
    calc
      _ = F * (P * F) * P := by noncomm_ring
      _ = F * (F * P) * P := by rw [hc.eq.symm]
      _ = (F * F) * (P * P) := by noncomm_ring
      _ = F * P := by rw [show F * F = F from selected_idempotent J h odd k (config k),
                         show P * P = P from ih]

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every subset $s$ and configuration $\sigma$, $E_{q,s}(\sigma)^\dagger=E_{q,s}(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem occupationProjector_hermitian (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) :
    (occupationProjector J h odd s config).conjTranspose =
      occupationProjector J h odd s config := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [occupationProjector_insert J h odd s k hk config, Matrix.conjTranspose_mul,
      selected_hermitian, ih]
    exact (selected_occupationProjector_commute J h odd s k (config k) config).eq.symm

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every configuration $\sigma$, $E_q(\sigma)\ne0$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem occupationProjector_full_ne_zero (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    occupationProjector J h odd Finset.univ config ≠ 0 := by
  intro hz
  have ht := occupationProjector_full_trace J h odd config
  rw [hz, Matrix.trace_zero] at ht
  exact zero_ne_one ht


/- The number projection extracts the bit encoded by a selected mode projection. -/
private lemma number_selected (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    number J h odd k * selected J h odd k b =
      if b then selected J h odd k b else 0 := by
  cases b
  · change number J h odd k * (1 - number J h odd k) = 0
    rw [mul_sub, mul_one, number_idempotent, sub_self]
  · exact number_idempotent J h odd k

/- Extract one occupied or vacant factor from a joint projection. -/
private lemma selected_mul_occupationProjector_erase (J h : ℝ) (odd : Bool)
    (s : Finset (ZMod N)) (k : ZMod N) (hk : k ∈ s) (config : ZMod N → Bool) :
    selected J h odd k (config k) * occupationProjector J h odd (s.erase k) config =
      occupationProjector J h odd s config := by
  exact Finset.mul_noncommProd_erase s hk (fun j => selected J h odd j (config j))
    (fun i _ j _ _ => selected_commute J h odd i j (config i) (config j))

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every cyclic $k$ and configuration $\sigma$, $n_kE_q(\sigma)=\sigma_kE_q(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §3, (62)–(64), p. 15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem number_occupationProjector (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (k : ZMod N) (hk : k ∈ s) (config : ZMod N → Bool) :
    number J h odd k * occupationProjector J h odd s config =
      if config k then occupationProjector J h odd s config else 0 := by
  rw [← selected_mul_occupationProjector_erase J h odd s k hk config,
    ← Matrix.mul_assoc, number_selected]
  cases config k <;> simp

/- Complementary selected projections annihilate one another. -/
private lemma selected_mul_complement (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    selected J h odd k b * selected J h odd k (!b) = 0 := by
  have hc := selected_add_complement J h odd k b
  have he : selected J h odd k (!b) = 1 - selected J h odd k b :=
    eq_sub_of_add_eq' hc
  rw [he, mul_sub, mul_one, selected_idempotent, sub_self]

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For distinct configurations $\sigma,\tau$, $E_q(\sigma)E_q(\tau)=0$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem occupationProjector_orthogonal (J h : ℝ) (odd : Bool)
    (config other : ZMod N → Bool) (hne : config ≠ other) :
    occupationProjector J h odd Finset.univ config *
      occupationProjector J h odd Finset.univ other = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hb : other k = !(config k) := by cases hc : config k <;> cases ho : other k <;> simp_all
  have he := selected_mul_occupationProjector_erase J h odd Finset.univ k
    (Finset.mem_univ k) config
  have hf := selected_mul_occupationProjector_erase J h odd Finset.univ k
    (Finset.mem_univ k) other
  rw [← he, ← hf]
  let F := selected J h odd k (config k)
  let G := selected J h odd k (other k)
  let P := occupationProjector J h odd (Finset.univ.erase k) config
  let Q := occupationProjector J h odd (Finset.univ.erase k) other
  have hc : Commute G P := selected_occupationProjector_commute J h odd _ k (other k) config
  change (F * P) * (G * Q) = 0
  calc
    _ = F * (P * G) * Q := by noncomm_ring
    _ = F * (G * P) * Q := by rw [hc.eq.symm]
    _ = (F * G) * (P * Q) := by noncomm_ring
    _ = 0 := by
      have hz : F * G = 0 := by dsimp [F, G]; rw [hb, selected_mul_complement]
      rw [hz, zero_mul]


/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every configuration $\sigma$, $\dim_{\mathbb C}\operatorname{ran}E_q(\sigma)=1$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem occupationProjector_full_rank (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    Module.finrank ℂ (LinearMap.range
      (occupationProjector J h odd Finset.univ config).toLin') = 1 := by
  have he : IsIdempotentElem (occupationProjector J h odd Finset.univ config).toLin' := by
    change Matrix.toLinAlgEquiv' (occupationProjector J h odd Finset.univ config) *
      Matrix.toLinAlgEquiv' (occupationProjector J h odd Finset.univ config) =
      Matrix.toLinAlgEquiv' (occupationProjector J h odd Finset.univ config)
    rw [← map_mul, occupationProjector_idempotent]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ he).trace (R := ℂ)
  rw [Matrix.trace_toLin'_eq, occupationProjector_full_trace] at ht
  exact_mod_cast ht.symm

private lemma full_projector_mul (J h : ℝ) (odd : Bool) (config other : ZMod N → Bool) :
    occupationProjector J h odd Finset.univ config *
      occupationProjector J h odd Finset.univ other =
        if config = other then occupationProjector J h odd Finset.univ config else 0 := by
  by_cases hc : config = other
  · subst other
    simpa only [ite_true] using occupationProjector_idempotent J h odd Finset.univ config
  · simpa only [hc, ite_false] using occupationProjector_orthogonal J h odd config other hc

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

Summing over all configurations gives $\sum_{\sigma\in\{0,1\}^N}E_q(\sigma)=I$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem occupationProjector_sum (J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, occupationProjector J h odd Finset.univ config) = 1 := by
  let S : Operator N := ∑ config : ZMod N → Bool, occupationProjector J h odd Finset.univ config
  have hs : S * S = S := by
    dsimp [S]
    simp only [Finset.sum_mul, Finset.mul_sum, full_projector_mul]
    simp
  have hi : (1 - S) * (1 - S) = 1 - S := by
    calc
      _ = 1 - S + (S * S - S) := by noncomm_ring
      _ = _ := by rw [hs]; simp
  have he : IsIdempotentElem (1 - S).toLin' := by
    change Matrix.toLinAlgEquiv' (1 - S) * Matrix.toLinAlgEquiv' (1 - S) =
      Matrix.toLinAlgEquiv' (1 - S)
    rw [← map_mul, hi]
  have ht : Matrix.trace (1 - S) = 0 := by
    simp [S, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_sum,
      occupationProjector_full_trace, QuantumIsingJordanWigner.Basis, Nat.cast_pow]
  have hz : (1 - S).toLin' = 0 :=
    LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he
      (by rw [Matrix.trace_toLin'_eq]; exact ht)
  have hm : (1 : Operator N) - S = 0 := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_zero]
    exact hz
  exact (sub_eq_zero.mp hm).symm

/-! ## D. The canonical many-body energy resolution -/

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every configuration $\sigma$, define its canonical energy $e_q(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§3, (64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def occupationEnergy (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) : ℝ :=
  (∑ k : ZMod N, if config k then bandEnergy J h odd k else 0) -
    (1 / 2 : ℝ) * ∑ k : ZMod N, bandEnergy J h odd k

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

For every configuration $\sigma$, $G_qE_q(\sigma)=e_q(\sigma)E_q(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem bogoliubovHamiltonian_occupationProjector (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    bogoliubovHamiltonian J h odd * occupationProjector J h odd Finset.univ config =
      (occupationEnergy J h odd config : ℂ) •
        occupationProjector J h odd Finset.univ config := by
  have hn (k : ZMod N) : number J h odd k *
      occupationProjector J h odd Finset.univ config =
        if config k then occupationProjector J h odd Finset.univ config else 0 :=
    number_occupationProjector J h odd Finset.univ k (Finset.mem_univ k) config
  have hi (k : ZMod N) : (bandEnergy J h odd k : ℂ) •
      (number J h odd k * occupationProjector J h odd Finset.univ config) =
        ((if config k then bandEnergy J h odd k else 0 : ℝ) : ℂ) •
          occupationProjector J h odd Finset.univ config := by
    rw [hn]
    cases config k <;> simp
  change ((∑ k : ZMod N, (bandEnergy J h odd k : ℂ) • number J h odd k) -
    (1 / 2 : ℂ) • (∑ k : ZMod N, (bandEnergy J h odd k : ℂ)) • (1 : Operator N)) * _ = _
  simp only [sub_mul, Finset.sum_mul, Matrix.smul_mul, one_mul, hi]
  rw [← Finset.sum_smul]
  simp only [occupationEnergy, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  module


/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge1$, and use representatives $0\le j,k<N$ for cyclic labels.
For any $t\in\mathbb C$ with $|t|=1$, define
$$C_t(k,j)=N^{-1/2}t^{-j}e^{-2\pi ijk/N},\qquad
d_{t,k}=\sum_jC_t(k,j)c_j.$$
The inverse transform of a matrix family $\Psi$ is
$\mathcal I_t\Psi(j)=N^{-1/2}t^j\sum_ke^{2\pi ijk/N}\Psi_k$.
Write $T_t\Phi(j)=t^jt\,t^{-\langle j+1\rangle}\Phi(\langle j+1\rangle)$,
where $\langle j+1\rangle$ is the cyclic representative; hence the wrap factor is $t^N$.
For $q\in\{0,1\}$, set $t_0=e^{i\pi/N}$, $t_1=1$,
$\lambda_{q,k}=t_qe^{2\pi ik/N}$ and $d_k=d_{t_q,k}$.
The partner labels are $p_0(k)=-k-1$ and $p_1(k)=-k$ modulo $N$.
Set $B_{q,k}=\lambda_{q,k}(d_k^\dagger d_k+d_k^\dagger d_{p_q(k)}^\dagger)$ and
$L_q=2h\sum_kd_k^\dagger d_k-hNI-J(\sum_kB_{q,k}+(\sum_kB_{q,k})^\dagger)$
for real $J,h$.

For real $J,h$, put
$w_{q,k}=2(h-J\operatorname{Re}\lambda_{q,k})+2iJ\operatorname{Im}\lambda_{q,k}$,
$\varepsilon_{q,k}=|w_{q,k}|$, $u_k=\cos(\arg(w_{q,k})/2)$ and
$v_k=\sin(\arg(w_{q,k})/2)$.
Use $\arg(0)=0$ and $\arg(w)=\pi$ for negative real $w$.
Define $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$ and
$\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$.
The canonical Hamiltonian is $G_q=\sum_k\varepsilon_{q,k}\gamma_k^\dagger\gamma_k-
\frac12(\sum_k\varepsilon_{q,k})I$.
The paired matrix is $A_{q,k}=\operatorname{Re}(w_{q,k})(d_k^\dagger d_k+
d_{p_q(k)}^\dagger d_{p_q(k)}-I)-i\operatorname{Im}(w_{q,k})
(d_k^\dagger d_{p_q(k)}^\dagger-d_{p_q(k)}d_k)$.

For a configuration $\sigma\in\{0,1\}^N$, write
$|\sigma|=\sum_k\sigma_k$, $n_k=\gamma_k^\dagger\gamma_k$, $v^{\rm vac}_k=I-n_k$,
$F_k=\gamma_k+\gamma_k^\dagger$ and $S_k(b)=n_k$ for $b=1$, $S_k(b)=I-n_k$ for $b=0$.
For a subset $s$ of the cyclic labels, put $E_{q,s}(\sigma)=\prod_{k\in s}S_k(\sigma_k)$
and $E_q(\sigma)=E_{q,\{0,\ldots,N-1\}}(\sigma)$.
The factors commute, and the empty product is $I$.
Define $e_q(\sigma)=\sum_k\sigma_k\varepsilon_{q,k}-\frac12\sum_k\varepsilon_{q,k}$,
$P_q=(I+(-1)^qP)/2$ and $Q_q(\sigma)=P_qE_q(\sigma)$.
All traces and range dimensions refer to the original complex spin space.

The canonical Hamiltonian has the resolution
$G_q=\sum_{\sigma\in\{0,1\}^N}e_q(\sigma)E_q(\sigma)$, retaining separate projections at equal
energies.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem bogoliubovHamiltonian_spectral_resolution (J h : ℝ) (odd : Bool) :
    bogoliubovHamiltonian J h odd =
      ∑ config : ZMod N → Bool, (occupationEnergy J h odd config : ℂ) •
        occupationProjector J h odd Finset.univ config := by
  calc
    _ = bogoliubovHamiltonian J h odd *
        (∑ config : ZMod N → Bool, occupationProjector J h odd Finset.univ config) := by
      rw [occupationProjector_sum, mul_one]
    _ = ∑ config : ZMod N → Bool, bogoliubovHamiltonian J h odd *
        occupationProjector J h odd Finset.univ config := Finset.mul_sum _ _ _
    _ = _ := by simp only [bogoliubovHamiltonian_occupationProjector]

end PhyslibExt.CondensedMatter.QuantumIsingOccupations
