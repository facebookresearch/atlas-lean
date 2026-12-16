/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingPhysicalSelection
public import PhyslibExt.CondensedMatter.QuantumIsingThermalTrace
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# The finite hyperbolic product for the original-spin Ising thermal trace

## i. Overview

For N=n+1≥2 and real β,J,h, the original periodic spin partition function
trace(exp(−β H_spin)) is the sum of its two physical parity sectors. The
canonical vacuum sign is δ_q=(−1)^m_q, where m_q counts the negative fixed
partner modes in the prescribed Bogoliubov chart. The physical occupation
weight is (1/2)(1+η_q(−1)^|σ|), with η_q=(−1)^q δ_q.

For labels k in ZMod N, the phases are λ₀,k=exp((2k+1)πi/N) and
λ₁,k=exp(2πik/N), using the representatives 0≤k<N. Write
w_q,k=2(h−J Re λ_q,k)+2iJ Im λ_q,k and ε_q,k=|w_q,k|.
The partner maps are κ₀(k)=−k−1 and κ₁(k)=−k. Thus
m_q=card{k:κ_q(k)=k and Re w_q,k<0}; zero energy is not counted.

The finite Boolean occupation sum gives
Z=2^(N−1) Σ_q[Π_k cosh(βε_q,k/2)+η_q Π_k sinh(βε_q,k/2)].
Here ε_q,k is the production band energy, twice the source's BdG thermal
energy. Zero band energy, arbitrary signed real parameters and odd N are
included. This is derived from the actual spin matrix exponential and the
original-spin physical projections, rather than an unrestricted Fock trace.

## ii. Key results

* `physicalStateProjector_rank_parity_weight`: the actual physical dimension weight.
* `physicalPartitionSum_cosh_sinh`: the finite product in one physical sector.
* `spinPartitionFunction_cosh_sinh`: the actual original-spin thermal trace.

## iii. Structure

* A. The physical parity weight and finite Boolean products.
* B. Boltzmann weights and hyperbolic products.
* C. The original periodic spin partition function.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
((283), (287), (289)–(291), pp. 66–67)][mbeng2024quantumIsing].
The prescribed chart, original-spin finite occupation derivation, odd lengths,
arbitrary real parameters and zero-energy extension are derived here.
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingThermalProduct

open QuantumIsingJordanWigner QuantumIsingBogoliubov QuantumIsingOccupations
open QuantumIsingPhysicalParity QuantumIsingVacuumParity QuantumIsingPhysicalSelection
open QuantumIsingThermalTrace

variable {N : ℕ} [NeZero N]

/-! ## A. The physical parity weight and finite Boolean products -/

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

Define the physical occupation-parity sign $\zeta_q=(-1)^q\delta_q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), (283), p. 66; (287), (289)–(291), p. 67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def thermalParitySign (J h : ℝ) (odd : Bool) : ℂ :=
  (if odd then (-1 : ℂ) else 1) * vacuumSign (N := N) J h odd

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

For every configuration $\sigma$,
$\operatorname{tr}Q_q(\sigma)=\tfrac12(1+\zeta_q(-1)^{|\sigma|})$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), (283), p. 66; (287), (289)–(291), p. 67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma physicalStateProjector_trace_parity_weight (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    Matrix.trace (physicalStateProjector J h odd config) =
      (1 / 2 : ℂ) * (1 + thermalParitySign (N := N) J h odd *
        (-1 : ℂ) ^ occupationCount config) := by
  simp only [physicalStateProjector, parityProjector, Matrix.smul_mul, add_mul, one_mul,
    QuantumIsingVacuumParity.parity_occupationProjector, Matrix.trace_smul,
    Matrix.trace_add, occupationProjector_full_trace, thermalParitySign, occupationCount]
  ring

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

For every configuration $\sigma$, $\dim_{\mathbb
C}\operatorname{ran}Q_q(\sigma)=\tfrac12(1+\zeta_q(-1)^{|\sigma|})$, with the dimension embedded
in $\mathbb C$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), (283), p. 66; (287), (289)–(291), p. 67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma physicalStateProjector_rank_parity_weight (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    (Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') : ℂ) =
      (1 / 2 : ℂ) * (1 + thermalParitySign (N := N) J h odd *
        (-1 : ℂ) ^ occupationCount config) := by
  rw [← physicalStateProjector_trace, physicalStateProjector_trace_parity_weight]

private lemma sum_bool_product (a b : ZMod N → ℂ) :
    (∑ config : ZMod N → Bool, ∏ k : ZMod N, if config k then b k else a k) =
      ∏ k : ZMod N, (a k + b k) := by
  classical
  simpa [add_comm] using
    (Fintype.prod_sum (fun (k : ZMod N) (v : Bool) => if v then b k else a k)).symm

private lemma signed_sum_bool_product (a b : ZMod N → ℂ) :
    (∑ config : ZMod N → Bool, (-1 : ℂ) ^ occupationCount config *
      ∏ k : ZMod N, if config k then b k else a k) =
      ∏ k : ZMod N, (a k - b k) := by
  classical
  have hsign (config : ZMod N → Bool) :
      (-1 : ℂ) ^ occupationCount config =
        ∏ k : ZMod N, (-1 : ℂ) ^ (if config k then 1 else 0 : ℕ) :=
    (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun k : ZMod N => if config k then 1 else 0) (-1 : ℂ)).symm
  calc
    _ = ∑ config : ZMod N → Bool,
        ∏ k : ZMod N, if config k then -b k else a k := by
      apply Finset.sum_congr rfl
      intro config _
      rw [hsign, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      cases config k <;> simp
    _ = _ := by
      simpa only [sub_eq_add_neg] using sum_bool_product a (fun k => -b k)

/-! ## B. Boltzmann weights and hyperbolic products -/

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

Define the product $C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ as a complex scalar.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), (283), p. 66; (287), (289)–(291), p. 67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def coshProduct (β J h : ℝ) (odd : Bool) : ℂ :=
  ∏ k : ZMod N, (Real.cosh (β * bandEnergy J h odd k / 2) : ℂ)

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

Define the product $S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$ as a complex scalar; a zero band
energy makes it zero.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), (283), p. 66; (287), (289)–(291), p. 67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def sinhProduct (β J h : ℝ) (odd : Bool) : ℂ :=
  ∏ k : ZMod N, (Real.sinh (β * bandEnergy J h odd k / 2) : ℂ)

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

For every configuration $\sigma$, $-\beta
e_q(\sigma)=\sum_k(1-2\sigma_k)\beta\varepsilon_{q,k}/2$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), (283), p. 66; (287), (289)–(291), p. 67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma boltzmannExponent_sum (β J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    -β * occupationEnergy J h odd config =
      ∑ k : ZMod N, if config k then -β * bandEnergy J h odd k / 2
        else β * bandEnergy J h odd k / 2 := by
  have hterm (k : ZMod N) :
      (if config k then -β * bandEnergy J h odd k / 2
        else β * bandEnergy J h odd k / 2) =
      -β * (if config k then bandEnergy J h odd k else 0) +
        (β / 2) * bandEnergy J h odd k := by
    cases config k <;> simp <;> ring
  simp_rw [hterm]
  rw [occupationEnergy, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

For every configuration $\sigma$, $e^{-\beta
e_q(\sigma)}=\prod_ke^{(1-2\sigma_k)\beta\varepsilon_{q,k}/2}$, with real exponentials embedded
in $\mathbb C$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), (283), p. 66; (287), (289)–(291), p. 67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma boltzmannWeight_product (β J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    (Real.exp (-β * occupationEnergy J h odd config) : ℂ) =
      ∏ k : ZMod N, if config k then (Real.exp (-β * bandEnergy J h odd k / 2) : ℂ)
        else (Real.exp (β * bandEnergy J h odd k / 2) : ℂ) := by
  change Complex.ofRealHom (Real.exp (-β * occupationEnergy J h odd config)) = _
  rw [boltzmannExponent_sum, Real.exp_sum, map_prod]
  apply Finset.prod_congr rfl
  intro k _
  cases config k <;> rfl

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

For every $N\ge1$ and real $\beta,J,h$, $\sum_{\sigma\in\{0,1\}^N}e^{-\beta
e_q(\sigma)}=2^NC_q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), (283), p. 66; (287), (289)–(291), p. 67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma boltzmannSum_cosh (β J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, (Real.exp (-β * occupationEnergy J h odd config) : ℂ)) =
      (2 : ℂ) ^ N * coshProduct (N := N) β J h odd := by
  classical
  simp_rw [boltzmannWeight_product]
  rw [sum_bool_product]
  calc
    _ = ∏ k : ZMod N, (2 : ℂ) * (Real.cosh (β * bandEnergy J h odd k / 2) : ℂ) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [Real.cosh_eq]
      push_cast
      simp only [neg_mul, neg_div]
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [coshProduct, ZMod.card]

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

For every $N\ge1$ and real $\beta,J,h$, $\sum_{\sigma\in\{0,1\}^N}(-1)^{|\sigma|}e^{-\beta
e_q(\sigma)}=2^NS_q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), (283), p. 66; (287), (289)–(291), p. 67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma signedBoltzmannSum_sinh (β J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, (-1 : ℂ) ^ occupationCount config *
      (Real.exp (-β * occupationEnergy J h odd config) : ℂ)) =
      (2 : ℂ) ^ N * sinhProduct (N := N) β J h odd := by
  classical
  simp_rw [boltzmannWeight_product]
  rw [signed_sum_bool_product]
  calc
    _ = ∏ k : ZMod N, (2 : ℂ) * (Real.sinh (β * bandEnergy J h odd k / 2) : ℂ) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [Real.sinh_eq]
      push_cast
      simp only [neg_mul, neg_div]
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [sinhProduct, ZMod.card]

/-! ## C. The original periodic spin partition function -/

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

For every $N\ge1$ and real $\beta,J,h$, $\sum_{\sigma\in\{0,1\}^N}e^{-\beta
e_q(\sigma)}\dim_{\mathbb C}\operatorname{ran}Q_q(\sigma)=2^{N-1}(C_q+\zeta_qS_q)$, with the
natural dimensions embedded in $\mathbb C$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
((283), (287), (289)–(291), pp. 66–67)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma physicalPartitionSum_cosh_sinh (β J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, (Real.exp (-β * occupationEnergy J h odd config) : ℂ) *
      (Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') : ℂ)) =
      (2 : ℂ) ^ (N - 1) * (coshProduct (N := N) β J h odd +
        thermalParitySign (N := N) J h odd * sinhProduct (N := N) β J h odd) := by
  classical
  simp_rw [physicalStateProjector_rank_parity_weight]
  calc
    _ = ∑ config : ZMod N → Bool,
        ((1 / 2 : ℂ) * (Real.exp (-β * occupationEnergy J h odd config) : ℂ) +
          ((1 / 2 : ℂ) * thermalParitySign (N := N) J h odd) *
            ((-1 : ℂ) ^ occupationCount config *
              (Real.exp (-β * occupationEnergy J h odd config) : ℂ))) := by
      apply Finset.sum_congr rfl
      intro config _
      ring
    _ = (1 / 2 : ℂ) *
        ((∑ config : ZMod N → Bool,
          (Real.exp (-β * occupationEnergy J h odd config) : ℂ)) +
          thermalParitySign (N := N) J h odd *
            ∑ config : ZMod N → Bool, (-1 : ℂ) ^ occupationCount config *
              (Real.exp (-β * occupationEnergy J h odd config) : ℂ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    _ = _ := by
      rw [boltzmannSum_cosh, signedBoltzmannSum_sinh]
      have hN : N = N - 1 + 1 := by have hp := NeZero.pos N; omega
      have hpow : (2 : ℂ) ^ N = (2 : ℂ) ^ (N - 1) * 2 := by
        conv_lhs => rw [hN, pow_succ]
      rw [hpow]
      ring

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $\beta\in\mathbb R$, put $\mathcal T=e^{-\beta H}$, with the finite matrix exponential,
and $Z=\operatorname{tr}\mathcal T$. Define
$C_q=\prod_k\cosh(\beta\varepsilon_{q,k}/2)$ and
$S_q=\prod_k\sinh(\beta\varepsilon_{q,k}/2)$, regarded as complex scalars.

For $N=n+1\ge2$ and real $\beta,J,h$, the original-spin partition function is
$$\operatorname{tr}e^{-\beta H}=2^{N-1}\sum_{q=0}^1(C_q+\zeta_qS_q).$$ Both bonds of the
two-site ring, odd lengths, signed parameters and zero energies are included.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
((283), (287), (289)–(291), pp. 66–67)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem spinPartitionFunction_cosh_sinh (n : ℕ) (hn : 1 ≤ n) (β J h : ℝ) :
    spinPartitionFunction n β J h = (2 : ℂ) ^ n *
      ((coshProduct (N := n + 1) β J h false +
          thermalParitySign (N := n + 1) J h false * sinhProduct (N := n + 1) β J h false) +
        (coshProduct (N := n + 1) β J h true +
          thermalParitySign (N := n + 1) J h true * sinhProduct (N := n + 1) β J h true)) := by
  rw [spinPartitionFunction_configurations n hn, physicalPartitionSum_cosh_sinh,
    physicalPartitionSum_cosh_sinh]
  simp only [Nat.add_sub_cancel]
  ring

end PhyslibExt.CondensedMatter.QuantumIsingThermalProduct
