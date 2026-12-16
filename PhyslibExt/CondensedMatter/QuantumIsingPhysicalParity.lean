/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingOccupations

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Physical parity of quantum Ising occupation states

## i. Overview

The original N-qubit parity is P = ∏_j Z_j. The canonical fermions are the
Fourier–Bogoliubov matrices on that same computational space. Their joint
occupation projections E_q(σ) resolve the quadratic Hamiltonian H_q.
The physical projection is Q_q(σ) = P_q E_q(σ), where P_q = (I + (−1)^q P)/2.
It may vanish: the unrestricted canonical resolution contains both spin parities.

The proofs transport the original parity through the site, Fourier and
Bogoliubov operators. Real coupling and field may have either sign, and zero
band energies are included. The projected spin-Hamiltonian results use N ≥ 2.

## ii. Key results

* `parity_bogoliubov`: the original spin parity anticommutes with each canonical fermion.
* `physicalStateProjector_idempotent`, `physicalStateProjector_hermitian`: physical projections.
* `physicalStateProjector_sum`: the configurations resolve the physical parity sector.
* `spinHamiltonian_physicalStateProjector`: the physical occupation energy equation.
* `spinHamiltonian_physical_resolution`: the original periodic spin Hamiltonian resolution.
* `physicalStateProjector_rank`: every physical configuration range has dimension zero or one.
* `physicalStateProjector_total_rank`: the physical ranges have total dimension 2^(N−1).

## iii. Structure

* A. Original parity and canonical fermions.
* B. Physical occupation projections and the spin Hamiltonian.
* C. Physical dimensions and traces.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (27)–(33), pp. 10–11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingPhysicalParity

open QuantumIsingJordanWigner QuantumIsingFourier QuantumIsingBogoliubov QuantumIsingOccupations
open MathlibExt.Quantum.PauliXZ

variable {N : ℕ}

/-! ## A. Original parity and canonical fermions -/

private lemma parity_pauli_site (j : Fin N) (b : Basis N) :
    parity N * pauliXZ (siteMask j) b = -(pauliXZ (siteMask j) b * parity N) := by
  classical
  have hd : (fun _ : Fin N => (1 : ZMod 2)) ⬝ᵥ siteMask j = 1 := by
    simp [dotProduct, siteMask]
  unfold parity
  rw [pauliXZ_mul, pauliXZ_mul]
  simp [hd, add_comm, show (1 : ZMod 2).val = 1 by decide]

/- Original spin parity P = ∏ Z_j anticommutes with a_j = (∏_{r<j} Z_r) X_j. -/
private lemma parity_majoranaX (j : Fin N) :
    parity N * majoranaX j = -(majoranaX j * parity N) :=
  parity_pauli_site j (prefixMask j)

/- Original spin parity P = ∏ Z_j anticommutes with b_j = (∏_{r<j} Z_r) Y_j. -/
private lemma parity_majoranaY (j : Fin N) :
    parity N * majoranaY j = -(majoranaY j * parity N) := by
  unfold majoranaY
  rw [Matrix.mul_smul, Matrix.smul_mul, parity_pauli_site]
  simp

/- On N qubits, P = ∏ Z_j anticommutes with c_j = (a_j + i b_j)/2. -/
private lemma parity_annihilation (j : Fin N) :
    parity N * annihilation j = -(annihilation j * parity N) := by
  simp only [annihilation, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul,
    parity_majoranaX, parity_majoranaY]
  module

/- On N qubits, P = ∏ Z_j anticommutes with c_j† = (a_j − i b_j)/2. -/
private lemma parity_creation (j : Fin N) :
    parity N * creation j = -(creation j * parity N) := by
  simp only [creation, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
    parity_majoranaX, parity_majoranaY]
  module

private lemma parity_adjoint_anticommute (A : Operator N)
    (hA : parity N * A = -(A * parity N)) :
    parity N * A.conjTranspose = -(A.conjTranspose * parity N) := by
  have ha := congrArg Matrix.conjTranspose hA
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, parity_adjoint] at ha
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [add_comm] using eq_neg_iff_add_eq_zero.mp ha

variable [NeZero N]

/- For N ≥ 1 and a unit-circle twist t, original spin parity anticommutes with
c̃_k = N⁻½ ∑_j t⁻ʲ exp(−2πi j k/N) c_j. The sum uses j : ZMod N. -/
private lemma parity_fourier (t : Circle) (k : ZMod N) :
    parity N * fourierAnnihilation t k = -(fourierAnnihilation t k * parity N) := by
  rw [fourierAnnihilation_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    siteAnnihilation, parity_annihilation, smul_neg, Finset.sum_neg_distrib]

/- For N ≥ 1 and a unit-circle twist t, P = ∏ Z_j anticommutes with c̃_k†,
the conjugate transpose of the Fourier annihilation matrix. -/
private lemma parity_fourierCreation (t : Circle) (k : ZMod N) :
    parity N * fourierCreation t k = -(fourierCreation t k * parity N) :=
  parity_adjoint_anticommute _ (parity_fourier t k)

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every cyclic $k$, $P\gamma_k=-\gamma_kP$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§2, (27)–(28), p. 10; §3, (62), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem parity_bogoliubov (J h : ℝ) (odd : Bool) (k : ZMod N) :
    parity N * bogoliubovAnnihilation J h odd k =
      -(bogoliubovAnnihilation J h odd k * parity N) := by
  simp only [bogoliubovAnnihilation, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    parity_fourier, parity_fourierCreation]
  module

/- P = ∏ Z_j anticommutes with γ_k†, for the canonical Ising mode at real J,h and parity q. -/
private lemma parity_bogoliubovCreation (J h : ℝ) (odd : Bool) (k : ZMod N) :
    parity N * (bogoliubovAnnihilation J h odd k).conjTranspose =
      -((bogoliubovAnnihilation J h odd k).conjTranspose * parity N) :=
  parity_adjoint_anticommute _ (parity_bogoliubov J h odd k)

/- Original spin parity commutes with n_k = γ_k†γ_k for real J,h and either parity label. -/
private lemma parity_number (J h : ℝ) (odd : Bool) (k : ZMod N) :
    Commute (parity N) (number J h odd k) := by
  change parity N * (_ * _) = (_ * _) * parity N
  rw [← Matrix.mul_assoc, parity_bogoliubovCreation, neg_mul, Matrix.mul_assoc,
    parity_bogoliubov, mul_neg, neg_neg, Matrix.mul_assoc]

/- Original spin parity anticommutes with the canonical Majorana flip F_k = γ_k + γ_k†. -/
private lemma parity_modeFlip (J h : ℝ) (odd : Bool) (k : ZMod N) :
    parity N * modeFlip J h odd k = -(modeFlip J h odd k * parity N) := by
  simp only [modeFlip, mul_add, add_mul, parity_bogoliubov, parity_bogoliubovCreation]
  module

/- P commutes with the selected factor n_k for b=true and I−n_k for b=false. -/
private lemma parity_selected (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    Commute (parity N) (selected J h odd k b) := by
  cases b
  · change parity N * (1 - number J h odd k) = (1 - number J h odd k) * parity N
    simp only [mul_sub, sub_mul, mul_one, one_mul, (parity_number J h odd k).eq]
  · exact parity_number J h odd k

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every subset $s$ and configuration $\sigma$, $PE_{q,s}(\sigma)=E_{q,s}(\sigma)P$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; §3, (62)–(64), p.
15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma parity_occupationProjector (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) : Commute (parity N) (occupationProjector J h odd s config) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [occupationProjector_empty]; exact Commute.one_right _
  | @insert k s hk ih =>
    rw [occupationProjector_insert J h odd s k hk config]
    exact (parity_selected J h odd k (config k)).mul_right ih

/- The physical parity projection P_q commutes with every canonical occupation projection. -/
private lemma parityProjector_occupationProjector (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) :
    Commute (parityProjector N odd) (occupationProjector J h odd s config) := by
  change parityProjector N odd * _ = _ * parityProjector N odd
  simp only [parityProjector, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    one_mul, mul_one, (parity_occupationProjector J h odd s config).eq]

/-! ## B. Physical occupation projections and the spin Hamiltonian -/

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every configuration $\sigma$, define the original-spin physical projection $Q_q(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; §3, (62)–(64), p.
15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def physicalStateProjector (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) : Operator N :=
  parityProjector N odd * occupationProjector J h odd Finset.univ config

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every configuration $\sigma$, $Q_q(\sigma)^2=Q_q(\sigma)$, including zero projections.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; §3, (62)–(64), p.
15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma physicalStateProjector_idempotent (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    physicalStateProjector J h odd config * physicalStateProjector J h odd config =
      physicalStateProjector J h odd config := by
  let P := parityProjector N odd
  let E := occupationProjector J h odd Finset.univ config
  have hc : Commute P E := parityProjector_occupationProjector J h odd Finset.univ config
  change (P * E) * (P * E) = P * E
  calc
    _ = P * (E * P) * E := by noncomm_ring
    _ = P * (P * E) * E := by rw [hc.eq.symm]
    _ = (P * P) * (E * E) := by noncomm_ring
    _ = P * E := by
      rw [show P * P = P from parity_projector_square N odd,
        show E * E = E from occupationProjector_idempotent J h odd Finset.univ config]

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every configuration $\sigma$, $Q_q(\sigma)^\dagger=Q_q(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; §3, (62)–(64), p.
15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma physicalStateProjector_hermitian (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    (physicalStateProjector J h odd config).conjTranspose =
      physicalStateProjector J h odd config := by
  rw [physicalStateProjector, Matrix.conjTranspose_mul,
    occupationProjector_hermitian, parity_projector_adjoint]
  exact (parityProjector_occupationProjector J h odd Finset.univ config).eq.symm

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For either sector $q$, $\sum_{\sigma\in\{0,1\}^N}Q_q(\sigma)=P_q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§2, (31)–(33), p. 11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem physicalStateProjector_sum (J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, physicalStateProjector J h odd config) =
      parityProjector N odd := by
  simp only [physicalStateProjector, ← Finset.mul_sum, occupationProjector_sum, mul_one]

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $N=n+1\ge2$ and every configuration $\sigma$, $HQ_q(\sigma)=e_q(\sigma)Q_q(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§2, (31)–(33), p. 11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem spinHamiltonian_physicalStateProjector (n : ℕ) (hn : 1 ≤ n) (J h : ℝ)
    (odd : Bool) (config : ZMod (n + 1) → Bool) :
    spinHamiltonian n J h * physicalStateProjector J h odd config =
      (occupationEnergy J h odd config : ℂ) • physicalStateProjector J h odd config := by
  simp only [physicalStateProjector]
  rw [← Matrix.mul_assoc, spin_hamiltonian_bogoliubov n hn J h odd, Matrix.mul_assoc,
    (parityProjector_occupationProjector J h odd Finset.univ config).eq,
    ← Matrix.mul_assoc, bogoliubovHamiltonian_occupationProjector, Matrix.smul_mul,
    (parityProjector_occupationProjector J h odd Finset.univ config).eq.symm]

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For $N=n+1\ge2$, $H=\sum_{q=0}^1\sum_{\sigma\in\{0,1\}^N}e_q(\sigma)Q_q(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§2, (31)–(33), p. 11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem spinHamiltonian_physical_resolution (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) :
    spinHamiltonian n J h =
      (∑ config : ZMod (n + 1) → Bool, (occupationEnergy J h false config : ℂ) •
        physicalStateProjector J h false config) +
      (∑ config : ZMod (n + 1) → Bool, (occupationEnergy J h true config : ℂ) •
        physicalStateProjector J h true config) := by
  calc
    _ = spinHamiltonian n J h *
        (parityProjector (n + 1) false + parityProjector (n + 1) true) := by
      rw [parity_projectors_add, mul_one]
    _ = spinHamiltonian n J h * (∑ config : ZMod (n + 1) → Bool,
          physicalStateProjector J h false config) +
        spinHamiltonian n J h * (∑ config : ZMod (n + 1) → Bool,
          physicalStateProjector J h true config) := by
      rw [physicalStateProjector_sum, physicalStateProjector_sum, mul_add]
    _ = _ := by simp only [Finset.mul_sum, spinHamiltonian_physicalStateProjector n hn]

/-! ## C. Physical dimensions and traces -/

/- The range of Q_q(σ) = P_q E_q(σ) is contained in the rank-one canonical range E_q(σ). -/
private lemma physicalStateProjector_range_le (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    LinearMap.range (physicalStateProjector J h odd config).toLin' ≤
      LinearMap.range (occupationProjector J h odd Finset.univ config).toLin' := by
  let E := occupationProjector J h odd Finset.univ config
  let P := parityProjector N odd
  have hQ : physicalStateProjector J h odd config = E * P :=
    (parityProjector_occupationProjector J h odd Finset.univ config).eq
  have hm : (physicalStateProjector J h odd config).toLin' = E.toLin' * P.toLin' := by
    change Matrix.toLinAlgEquiv' (physicalStateProjector J h odd config) =
      Matrix.toLinAlgEquiv' E * Matrix.toLinAlgEquiv' P
    rw [← map_mul, hQ]
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨P.toLin' x, ?_⟩
  change (E.toLin' * P.toLin') x = (physicalStateProjector J h odd config).toLin' x
  rw [hm]

/- For N ≥ 1, real J,h, spin parity q and σ : ZMod N → Bool, the complex dimension of the
range of Q_q(σ) = P_q E_q(σ) is zero or one. Here P_q = (I+(−1)^q∏ Z_j)/2 and
E_q(σ) = ∏_k (γ_k†γ_k if σ_k=true, otherwise I−γ_k†γ_k) on the original spin space.
This statement does not yet identify which configurations have nonzero physical projection.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (27)–(33), pp. 10–11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The source uses even lengths, J > 0 and the nonsingular chart (56). The physical
configuration ranks, odd lengths, signed J,h and zero/negative-axis charts are derived here. -/
private lemma physicalStateProjector_rank (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') = 0 ∨
      Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') = 1 := by
  have hl := Submodule.finrank_mono (physicalStateProjector_range_le J h odd config)
  rw [occupationProjector_full_rank] at hl
  omega

/- For N ≥ 1, original spin parity P = ∏ Z_j has trace zero. -/
private lemma parity_trace_zero : Matrix.trace (parity N) = 0 := by
  let j : Fin N := ⟨0, NeZero.pos N⟩
  have hm : spinX j * parity N * spinX j = -parity N := by
    calc
      _ = spinX j * (parity N * spinX j) := by rw [Matrix.mul_assoc]
      _ = spinX j * -(spinX j * parity N) := by rw [parity_spinX]
      _ = -(spinX j * spinX j * parity N) := by noncomm_ring
      _ = -parity N := by rw [spinX_square, one_mul]
  have ht : Matrix.trace (parity N) = -Matrix.trace (parity N) := by
    calc
      _ = Matrix.trace (spinX j * parity N * spinX j) := by
        rw [Matrix.trace_mul_cycle, spinX_square, one_mul]
      _ = -Matrix.trace (parity N) := by rw [hm, Matrix.trace_neg]
  linear_combination (1 / 2 : ℂ) * ht

/- For N ≥ 1, either physical parity projector P_q = (I+(−1)^q∏ Z_j)/2 has trace 2^(N−1). -/
private lemma parityProjector_trace (odd : Bool) :
    Matrix.trace (parityProjector N odd) = (2 : ℂ) ^ (N - 1) := by
  have ht : Matrix.trace (parityProjector N odd) = (1 / 2 : ℂ) * (2 : ℂ) ^ N := by
    cases odd <;>
      simp [parityProjector, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
        parity_trace_zero, Basis, ZMod.card, Nat.cast_pow]
  rw [ht]
  have hN : N = N - 1 + 1 := by have hp := NeZero.pos N; omega
  conv_lhs => rw [hN, pow_succ]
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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For every configuration $\sigma$, $\operatorname{tr}Q_q(\sigma)=\dim_{\mathbb
C}\operatorname{ran}Q_q(\sigma)$, with the natural dimension embedded in $\mathbb C$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §2, (27)–(33), pp. 10–11; §3, (62)–(64), p.
15][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma physicalStateProjector_trace (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    Matrix.trace (physicalStateProjector J h odd config) =
      (Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') : ℂ) := by
  have hi : IsIdempotentElem (physicalStateProjector J h odd config).toLin' := by
    change Matrix.toLinAlgEquiv' (physicalStateProjector J h odd config) *
      Matrix.toLinAlgEquiv' (physicalStateProjector J h odd config) =
        Matrix.toLinAlgEquiv' (physicalStateProjector J h odd config)
    rw [← map_mul, physicalStateProjector_idempotent]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace (R := ℂ)
  rw [Matrix.trace_toLin'_eq] at ht
  exact ht

/- Summing tr(Q_q(σ)) over σ : ZMod N → Bool gives 2^(N−1) for either physical parity q. -/
private lemma physicalStateProjector_trace_sum (J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, Matrix.trace (physicalStateProjector J h odd config)) =
      (2 : ℂ) ^ (N - 1) := by
  rw [← Matrix.trace_sum, physicalStateProjector_sum, parityProjector_trace]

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

Let $N=n+1\ge1$ and $J,h\in\mathbb R$. On $\mathcal H_N$, define
$$H_{\rm open}=-J\sum_{j=0}^{N-2}X_jX_{j+1}-h\sum_jZ_j,\qquad
H=H_{\rm open}-JX_{N-1}X_0.$$
The closing bond includes the one-site self-bond and both bonds of the two-site ring.
For $q\in\{0,1\}$, put $P_q=(I+(-1)^qP)/2$ and
$$K_q=ih\sum_ja_jb_j+iJ\sum_{j=0}^{N-2}b_ja_{j+1}-(-1)^qiJb_{N-1}a_0.$$
Here $q=0$ is even spin parity and $q=1$ is odd spin parity.

For either sector $q$, $\sum_{\sigma\in\{0,1\}^N}\dim_{\mathbb
C}\operatorname{ran}Q_q(\sigma)=2^{N-1}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§2, pp. 10–11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma physicalStateProjector_total_rank (J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool,
      Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin')) =
      2 ^ (N - 1) := by
  have ht := physicalStateProjector_trace_sum (N := N) J h odd
  simp only [physicalStateProjector_trace] at ht
  exact_mod_cast ht

end PhyslibExt.CondensedMatter.QuantumIsingPhysicalParity
