/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingVacuumParity

/-!
# Explicit physical occupations of the finite quantum Ising chain

## i. Overview

For every positive length, real J,h and either spin-parity sector q, a canonical
occupation configuration σ is physical precisely when (m_q+|σ|) mod 2 = q.
Here q=0 for odd=false and q=1 for odd=true, |σ| counts occupied labels,
and m_q=card{k:κ_q(k)=k and Re w_q,k<0}. The partners are κ₀(k)=−k−1
and κ₁(k)=−k in ZMod N, with w_q,k=2(h−J Re λ_q,k)+2iJ Im λ_q,k.
The phases are λ₀,k=exp((2k+1)πi/N) and λ₁,k=exp(2πik/N), using 0≤k<N.
Zero band energy is not counted. This criterion follows from the
original-spin vacuum sign; it does not choose that sign to fit the sector.

The projected matrix Q_q(σ) equals the rank-one canonical projection E_q(σ)
when this criterion holds, and equals zero otherwise. Exactly 2^(N−1)
configurations are selected in each sector, including N=1 and degenerate energies.

## ii. Key results

* `physicalStateProjector_eq_ite`: the explicit rank-one or zero matrix selection.
* `physicalStateProjector_rank_eq`: the dimension indicator of the arithmetic criterion.
* `physicalConfigurationCount_eq`: the number of selected configurations in either sector.

## iii. Structure

* A. Occupation counts and the original-spin parity criterion.
* B. Physical matrices, ranks and configuration counts.
* C. The positive-field Fourier reference.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
((27)–(33), pp. 10–11; (62)–(64), p. 15; (287), p. 67)][mbeng2024quantumIsing].
The finite original-spin arithmetic selection, every positive length, arbitrary real
J,h, prescribed zero-energy branch and configuration counts are derived here.
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingPhysicalSelection

open QuantumIsingJordanWigner QuantumIsingBogoliubov QuantumIsingOccupations
open QuantumIsingPhysicalParity
open QuantumIsingVacuumParity

variable {N : ℕ} [NeZero N]

/-! ## A. Occupation counts and the original-spin parity criterion -/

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

Let $M_{q,k}=I-2n_k$ and $M_{q,s}=\prod_{k\in s}M_{q,k}$.
Define $s_{q,k}=-1$ if $p_q(k)=k$ and $\operatorname{Re}w_{q,k}<0$, and $s_{q,k}=1$ otherwise.
Put $m_q=\#\{k:p_q(k)=k,\ \operatorname{Re}w_{q,k}<0\}$,
$\delta_q=\prod_ks_{q,k}$ and $\zeta_q=(-1)^q\delta_q$.
A configuration is physical exactly when $(m_q+|\sigma|)\bmod2=q$.
Zero energy contributes no negative fixed mode. No restriction on the signs of $J,h$
or on the parity of $N$ is imposed.

For every configuration $\sigma$, define its occupation count $|\sigma|=\sum_k\sigma_k$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; (62)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
def occupationCount (config : ZMod N → Bool) : ℕ :=
  ∑ k : ZMod N, if config k then 1 else 0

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

Let $M_{q,k}=I-2n_k$ and $M_{q,s}=\prod_{k\in s}M_{q,k}$.
Define $s_{q,k}=-1$ if $p_q(k)=k$ and $\operatorname{Re}w_{q,k}<0$, and $s_{q,k}=1$ otherwise.
Put $m_q=\#\{k:p_q(k)=k,\ \operatorname{Re}w_{q,k}<0\}$,
$\delta_q=\prod_ks_{q,k}$ and $\zeta_q=(-1)^q\delta_q$.
A configuration is physical exactly when $(m_q+|\sigma|)\bmod2=q$.
Zero energy contributes no negative fixed mode. No restriction on the signs of $J,h$
or on the parity of $N$ is imposed.

Define the physical-configuration predicate by $(m_q+|\sigma|)\bmod2=q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; (62)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
def physicalConfiguration (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) : Prop :=
  (negativeFixedCount (N := N) J h odd + occupationCount config) % 2 =
    if odd then 1 else 0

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

Let $M_{q,k}=I-2n_k$ and $M_{q,s}=\prod_{k\in s}M_{q,k}$.
Define $s_{q,k}=-1$ if $p_q(k)=k$ and $\operatorname{Re}w_{q,k}<0$, and $s_{q,k}=1$ otherwise.
Put $m_q=\#\{k:p_q(k)=k,\ \operatorname{Re}w_{q,k}<0\}$,
$\delta_q=\prod_ks_{q,k}$ and $\zeta_q=(-1)^q\delta_q$.
A configuration is physical exactly when $(m_q+|\sigma|)\bmod2=q$.
Zero energy contributes no negative fixed mode. No restriction on the signs of $J,h$
or on the parity of $N$ is imposed.

For fixed $N,J,h,q,\sigma$, the predicate $(m_q+|\sigma|)\bmod2=q$ has a classical decision
procedure; no algorithm for deciding signs of arbitrary real input is asserted.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; (62)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable instance physicalConfiguration_decidable (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) : Decidable (physicalConfiguration J h odd config) :=
  inferInstanceAs (Decidable
    ((negativeFixedCount (N := N) J h odd + occupationCount config) % 2 =
      if odd then 1 else 0))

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

Let $M_{q,k}=I-2n_k$ and $M_{q,s}=\prod_{k\in s}M_{q,k}$.
Define $s_{q,k}=-1$ if $p_q(k)=k$ and $\operatorname{Re}w_{q,k}<0$, and $s_{q,k}=1$ otherwise.
Put $m_q=\#\{k:p_q(k)=k,\ \operatorname{Re}w_{q,k}<0\}$,
$\delta_q=\prod_ks_{q,k}$ and $\zeta_q=(-1)^q\delta_q$.
A configuration is physical exactly when $(m_q+|\sigma|)\bmod2=q$.
Zero energy contributes no negative fixed mode. No restriction on the signs of $J,h$
or on the parity of $N$ is imposed.

Define $D_q=\#\{\sigma\in\{0,1\}^N:(m_q+|\sigma|)\bmod2=q\}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; (62)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def physicalConfigurationCount (J h : ℝ) (odd : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun config : ZMod N → Bool =>
    physicalConfiguration J h odd config).card

private lemma neg_one_pow_mod_two (n : ℕ) :
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
  apply neg_one_pow_congr
  simp [Nat.even_iff]

omit [NeZero N] in
private lemma finrank_range_zero :
    Module.finrank ℂ (LinearMap.range (0 : Operator N).toLin') = 0 := by
  change Module.finrank ℂ (LinearMap.range (Matrix.toLinAlgEquiv' (0 : Operator N))) = 0
  rw [map_zero]
  simp

/- Original spin parity acts on E_q(σ) by (−1)^(m_q+|σ|), where m_q
counts negative fixed modes and |σ| counts occupied labels. -/
private lemma parity_occupationProjector_count (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    parity N * occupationProjector J h odd Finset.univ config =
      (-1 : ℂ) ^ (negativeFixedCount (N := N) J h odd + occupationCount config) •
        occupationProjector J h odd Finset.univ config := by
  rw [QuantumIsingVacuumParity.parity_occupationProjector,
    vacuumSign_eq_neg_one_pow, pow_add]
  rfl

/-! ## B. Physical matrices, ranks and configuration counts -/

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

Let $M_{q,k}=I-2n_k$ and $M_{q,s}=\prod_{k\in s}M_{q,k}$.
Define $s_{q,k}=-1$ if $p_q(k)=k$ and $\operatorname{Re}w_{q,k}<0$, and $s_{q,k}=1$ otherwise.
Put $m_q=\#\{k:p_q(k)=k,\ \operatorname{Re}w_{q,k}<0\}$,
$\delta_q=\prod_ks_{q,k}$ and $\zeta_q=(-1)^q\delta_q$.
A configuration is physical exactly when $(m_q+|\sigma|)\bmod2=q$.
Zero energy contributes no negative fixed mode. No restriction on the signs of $J,h$
or on the parity of $N$ is imposed.

For every configuration $\sigma$, $Q_q(\sigma)=E_q(\sigma)$ if $(m_q+|\sigma|)\bmod2=q$, and
$Q_q(\sigma)=0$ otherwise.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) ((27)–(33), pp. 10–11;
(62)–(64), p. 15; (287), p. 67)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma physicalStateProjector_eq_ite (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    physicalStateProjector J h odd config =
      if physicalConfiguration J h odd config then
        occupationProjector J h odd Finset.univ config else 0 := by
  classical
  have hm : (negativeFixedCount (N := N) J h odd + occupationCount config) % 2 = 0 ∨
      (negativeFixedCount (N := N) J h odd + occupationCount config) % 2 = 1 := by omega
  rw [physicalStateProjector, parityProjector, Matrix.smul_mul, add_mul, one_mul,
    Matrix.smul_mul, parity_occupationProjector_count, neg_one_pow_mod_two]
  cases odd <;> rcases hm with hm | hm <;> simp [physicalConfiguration, hm] <;> module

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

Let $M_{q,k}=I-2n_k$ and $M_{q,s}=\prod_{k\in s}M_{q,k}$.
Define $s_{q,k}=-1$ if $p_q(k)=k$ and $\operatorname{Re}w_{q,k}<0$, and $s_{q,k}=1$ otherwise.
Put $m_q=\#\{k:p_q(k)=k,\ \operatorname{Re}w_{q,k}<0\}$,
$\delta_q=\prod_ks_{q,k}$ and $\zeta_q=(-1)^q\delta_q$.
A configuration is physical exactly when $(m_q+|\sigma|)\bmod2=q$.
Zero energy contributes no negative fixed mode. No restriction on the signs of $J,h$
or on the parity of $N$ is imposed.

For every configuration $\sigma$, $\dim_{\mathbb C}\operatorname{ran}Q_q(\sigma)=1$ if
$(m_q+|\sigma|)\bmod2=q$, and equals $0$ otherwise.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; (62)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma physicalStateProjector_rank_eq (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') =
      if physicalConfiguration J h odd config then 1 else 0 := by
  classical
  by_cases hc : physicalConfiguration J h odd config
  · have hQ : physicalStateProjector J h odd config =
        occupationProjector J h odd Finset.univ config := by
      rw [physicalStateProjector_eq_ite, ite_eq_left hc]
    rw [hQ, ite_eq_left hc]
    exact occupationProjector_full_rank J h odd config
  · have hQ : physicalStateProjector J h odd config = 0 := by
      rw [physicalStateProjector_eq_ite, ite_eq_right hc]
    rw [hQ, ite_eq_right hc]
    exact finrank_range_zero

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

Let $M_{q,k}=I-2n_k$ and $M_{q,s}=\prod_{k\in s}M_{q,k}$.
Define $s_{q,k}=-1$ if $p_q(k)=k$ and $\operatorname{Re}w_{q,k}<0$, and $s_{q,k}=1$ otherwise.
Put $m_q=\#\{k:p_q(k)=k,\ \operatorname{Re}w_{q,k}<0\}$,
$\delta_q=\prod_ks_{q,k}$ and $\zeta_q=(-1)^q\delta_q$.
A configuration is physical exactly when $(m_q+|\sigma|)\bmod2=q$.
Zero energy contributes no negative fixed mode. No restriction on the signs of $J,h$
or on the parity of $N$ is imposed.

For every configuration $\sigma$, $Q_q(\sigma)\ne0$ exactly when $(m_q+|\sigma|)\bmod2=q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; (62)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma physicalStateProjector_ne_zero_iff (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    physicalStateProjector J h odd config ≠ 0 ↔ physicalConfiguration J h odd config := by
  classical
  have hE : occupationProjector J h odd Finset.univ config ≠ 0 := by
    intro hz
    have hr := occupationProjector_full_rank J h odd config
    rw [hz, finrank_range_zero] at hr
    norm_num at hr
  by_cases hc : physicalConfiguration J h odd config <;>
    simp [physicalStateProjector_eq_ite, hc, hE]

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

Let $M_{q,k}=I-2n_k$ and $M_{q,s}=\prod_{k\in s}M_{q,k}$.
Define $s_{q,k}=-1$ if $p_q(k)=k$ and $\operatorname{Re}w_{q,k}<0$, and $s_{q,k}=1$ otherwise.
Put $m_q=\#\{k:p_q(k)=k,\ \operatorname{Re}w_{q,k}<0\}$,
$\delta_q=\prod_ks_{q,k}$ and $\zeta_q=(-1)^q\delta_q$.
A configuration is physical exactly when $(m_q+|\sigma|)\bmod2=q$.
Zero energy contributes no negative fixed mode. No restriction on the signs of $J,h$
or on the parity of $N$ is imposed.

For either sector $q$, $\#\{\sigma\in\{0,1\}^N:(m_q+|\sigma|)\bmod2=q\}=2^{N-1}$, including
$N=1$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners*, arXiv:2009.09208v2 (2024) ((27)–(33), pp. 10–11;
(62)–(64), p. 15; (287), p. 67)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma physicalConfigurationCount_eq (J h : ℝ) (odd : Bool) :
    physicalConfigurationCount (N := N) J h odd = 2 ^ (N - 1) := by
  classical
  have ht := physicalStateProjector_total_rank (N := N) J h odd
  simp only [physicalStateProjector_rank_eq] at ht
  simpa [physicalConfigurationCount] using ht

/-! ## C. The positive-field Fourier reference -/

/- At J=0,h=1, there are no negative fixed modes in either momentum sector. -/
private lemma negativeFixedCount_free (odd : Bool) : negativeFixedCount (N := N) 0 1 odd = 0 := by
  classical
  simp [negativeFixedCount, bandVector]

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

Let $M_{q,k}=I-2n_k$ and $M_{q,s}=\prod_{k\in s}M_{q,k}$.
Define $s_{q,k}=-1$ if $p_q(k)=k$ and $\operatorname{Re}w_{q,k}<0$, and $s_{q,k}=1$ otherwise.
Put $m_q=\#\{k:p_q(k)=k,\ \operatorname{Re}w_{q,k}<0\}$,
$\delta_q=\prod_ks_{q,k}$ and $\zeta_q=(-1)^q\delta_q$.
A configuration is physical exactly when $(m_q+|\sigma|)\bmod2=q$.
Zero energy contributes no negative fixed mode. No restriction on the signs of $J,h$
or on the parity of $N$ is imposed.

At $J=0,h=1$, $\delta_q=1$ for either sector $q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; (62)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma vacuumSign_free (odd : Bool) : vacuumSign (N := N) 0 1 odd = 1 := by
  rw [vacuumSign_eq_neg_one_pow, negativeFixedCount_free]
  simp

/- At J=0,h=1, a configuration is physical exactly when |σ| mod 2=q,
with q=1 for odd=true and q=0 for odd=false. -/
private lemma physicalConfiguration_free (odd : Bool) (config : ZMod N → Bool) :
    physicalConfiguration 0 1 odd config ↔
      occupationCount config % 2 = if odd then 1 else 0 := by
  simp [physicalConfiguration, negativeFixedCount_free]

end PhyslibExt.CondensedMatter.QuantumIsingPhysicalSelection
