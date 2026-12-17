/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingMagnetization

/-!
# Actual critical quantum Ising connected correlations

## i. Overview

On the original periodic N-spin space, use H = −J ΣXX − J ΣZ, J > 0,
and the constructed empty antiperiodic Bogoliubov projector Q. For N ≥ 2
this is the physical ground density certified by QuantumIsingMagnetization,
including odd N and the doubled two-site bond. The observable is
Re tr(Z₀ZᵣQ) − Re tr(Z₀Q) Re tr(ZᵣQ), with the original Pauli matrices.
For 1 ≤ r < N it equals
1/[N² sin((2r−1)π/(2N)) sin((2r+1)π/(2N))].
At fixed r ≥ 1 its thermodynamic limit is 4/[π²(4r²−1)]; the subsequent
r²-scaled large-distance limit is 1/π². Coincidence is covered by the
all-site formula and is excluded from the distinct-site evaluation.

## ii. Key results

* `modeField_four_trace`: signed Wick trace derived from concrete matrix CAR.
* `mixed_contraction_finite`: exact finite mixed trace retaining seam signs.
* `actual_covariance_real_general`: all-site connected Pauli covariance.
* `critical_connected_covariance`: the distinct-site finite sine formula.
* `critical_connected_covariance_tendsto`: the fixed-distance thermodynamic limit.
* `critical_connected_covariance_scaled_limit`: the subsequent r²-scaled limit.

## iii. Table of contents

* A. Concrete mode fields and vacuum Wick traces.
* B. Inverse transformations and actual site Majoranas.
* C. Site contractions and connected matrix traces.
* D. Odd antiperiodic finite trigonometric sums.
* E. Finite mixed contraction and both seam signs.
* F. Actual original-spin covariance.
* G. Two successive limits of the physical observable.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21; §8, (229)–(235), p. 55)][mbeng2024quantumIsing].
The finite antiperiodic evaluation and the two successive limits are derived
here from the explicit original-spin model. The normalization is Z = I − 2c†c.
-/

@[expose] public section
open scoped BigOperators ComplexOrder Topology
open Filter PhyslibExt.CondensedMatter
open QuantumIsingJordanWigner QuantumIsingFourier QuantumIsingBogoliubov
  QuantumIsingMagnetization QuantumIsingCritical

namespace PhyslibExt.CondensedMatter.QuantumIsingCorrelations

variable {N : ℕ} [NeZero N]


/-! ## A. Concrete mode fields and vacuum Wick traces -/

/-- For $N\ge1$, a coefficient pair $a=(a^-,a^+)$ consists of two functions
from the cyclic labels $0,\ldots,N-1$ to $\mathbb C$.

Define the coefficient space $(\mathbb Z/N\mathbb Z\to\mathbb C)\times(\mathbb Z/N\mathbb
Z\to\mathbb C)$.

Source: derived here as the coefficient space of a finite mode field. -/
abbrev Coefficients (N : ℕ) := (ZMod N → ℂ) × (ZMod N → ℂ)

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

Define the annihilation matrix $A(a)=\sum_k a^-_k\gamma_k$.

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
noncomputable def annPart (J h : ℝ) (odd : Bool) (a : Coefficients N) : Operator N :=
  ∑ k, a.1 k • bogoliubovAnnihilation J h odd k

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

Define the creation matrix $D(a)=\sum_k a^+_k\gamma_k^\dagger$.

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
noncomputable def crePart (J h : ℝ) (odd : Bool) (a : Coefficients N) : Operator N :=
  ∑ k, a.2 k • (bogoliubovAnnihilation J h odd k).conjTranspose

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

Define the matrix field $\Phi(a)=A(a)+D(a)$.

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
noncomputable def modeField (J h : ℝ) (odd : Bool) (a : Coefficients N) : Operator N :=
  annPart J h odd a + crePart J h odd a

/-- For $N\ge1$, a coefficient pair $a=(a^-,a^+)$ consists of two functions
from the cyclic labels $0,\ldots,N-1$ to $\mathbb C$.

Define the bilinear scalar $\chi(a,b)=\sum_{k=0}^{N-1}a^-_kb^+_k$. Complex conjugation is not part
of this definition.

Source: derived here as the contraction of finite annihilation and creation coefficients. -/
noncomputable def contraction (a b : Coefficients N) : ℂ := ∑ k, a.1 k * b.2 k

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

For every coefficient pair $a$, $A(a)Q_q=0$.

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
lemma annPart_vacuum (J h : ℝ) (odd : Bool) (a : Coefficients N) :
    annPart J h odd a * vacuum J h odd = 0 := by
  simp [annPart, Finset.sum_mul, annihilator_vacuum]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

For every coefficient pair $a$, $Q_qD(a)=0$.

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
lemma vacuum_crePart (J h : ℝ) (odd : Bool) (a : Coefficients N) :
    vacuum J h odd * crePart J h odd a = 0 := by
  simp [crePart, Finset.mul_sum, vacuum_creation]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

For every two coefficient pairs, $A(a)A(b)+A(b)A(a)=0$.

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
lemma annPart_anticommute (J h : ℝ) (odd : Bool) (a b : Coefficients N) :
    annPart J h odd a * annPart J h odd b +
      annPart J h odd b * annPart J h odd a = 0 := by
  rw [annPart, annPart, weighted_anticommutator]
  simp [bogoliubov_all_anticommute]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

For every two coefficient pairs, $A(a)D(b)+D(b)A(a)=\chi(a,b)I$.

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
lemma mixedPart_car (J h : ℝ) (odd : Bool) (a b : Coefficients N) :
    annPart J h odd a * crePart J h odd b +
      crePart J h odd b * annPart J h odd a =
        contraction a b • (1 : Operator N) := by
  rw [annPart, crePart, weighted_anticommutator]
  simp only [bogoliubov_all_car, smul_ite, smul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul]
  rfl

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

For every two coefficient pairs, $A(a)\Phi(b)+\Phi(b)A(a)=\chi(a,b)I$.

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
lemma annPart_field_car (J h : ℝ) (odd : Bool) (a b : Coefficients N) :
    annPart J h odd a * modeField J h odd b +
      modeField J h odd b * annPart J h odd a =
        contraction a b • (1 : Operator N) := by
  calc
    _ = (annPart J h odd a * annPart J h odd b +
          annPart J h odd b * annPart J h odd a) +
        (annPart J h odd a * crePart J h odd b +
          crePart J h odd b * annPart J h odd a) := by
      unfold modeField
      noncomm_ring
    _ = _ := by rw [annPart_anticommute, mixedPart_car, zero_add]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

For every two coefficient pairs, $A(a)\Phi(b)Q_q=\chi(a,b)Q_q$.

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
lemma annPart_field_vacuum (J h : ℝ) (odd : Bool) (a b : Coefficients N) :
    annPart J h odd a * modeField J h odd b * vacuum J h odd =
      contraction a b • vacuum J h odd := by
  have hc := congrArg (fun A : Operator N => A * vacuum J h odd)
    (annPart_field_car J h odd a b)
  simpa only [add_mul, Matrix.mul_assoc, annPart_vacuum, mul_zero, add_zero,
    Matrix.smul_mul, one_mul] using hc

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

For every coefficient pair $a$ and complex operator $R$ on $\mathcal H_N$,
$\operatorname{tr}(D(a)RQ_q)=0$.

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
lemma creation_left_trace (J h : ℝ) (odd : Bool) (a : Coefficients N) (R : Operator N) :
    Matrix.trace (crePart J h odd a * R * vacuum J h odd) = 0 := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, vacuum_crePart, zero_mul,
    Matrix.trace_zero]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

For every two coefficient pairs, $\operatorname{tr}(\Phi(a)\Phi(b)Q_q)=\chi(a,b)$.

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
lemma modeField_pair_trace (J h : ℝ) (odd : Bool) (a b : Coefficients N) :
    Matrix.trace (modeField J h odd a * modeField J h odd b * vacuum J h odd) =
      contraction a b := by
  rw [modeField, add_mul, add_mul, Matrix.trace_add, creation_left_trace, add_zero,
    annPart_field_vacuum, Matrix.trace_smul, vacuum_trace]
  simp

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

For every four coefficient pairs,
$$
A(a)\Phi(b)\Phi(c)\Phi(d)Q_q
=\chi(a,b)\Phi(c)\Phi(d)Q_q-\chi(a,c)\Phi(b)\Phi(d)Q_q
+\chi(a,d)\Phi(b)\Phi(c)Q_q.
$$

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
lemma annPart_four_vacuum (J h : ℝ) (odd : Bool) (a b c d : Coefficients N) :
    annPart J h odd a * modeField J h odd b * modeField J h odd c *
      modeField J h odd d * vacuum J h odd =
      contraction a b • (modeField J h odd c * modeField J h odd d * vacuum J h odd) -
      contraction a c • (modeField J h odd b * modeField J h odd d * vacuum J h odd) +
      contraction a d • (modeField J h odd b * modeField J h odd c * vacuum J h odd) := by
  calc
    _ = (annPart J h odd a * modeField J h odd b +
          modeField J h odd b * annPart J h odd a) *
          modeField J h odd c * modeField J h odd d * vacuum J h odd -
        modeField J h odd b * (annPart J h odd a * modeField J h odd c +
          modeField J h odd c * annPart J h odd a) *
          modeField J h odd d * vacuum J h odd +
        modeField J h odd b * modeField J h odd c *
          (annPart J h odd a * modeField J h odd d +
            modeField J h odd d * annPart J h odd a) * vacuum J h odd -
        modeField J h odd b * modeField J h odd c * modeField J h odd d *
          (annPart J h odd a * vacuum J h odd) := by noncomm_ring
    _ = _ := by
      rw [annPart_field_car, annPart_field_car, annPart_field_car, annPart_vacuum]
      simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, mul_zero, sub_zero]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
A coefficient pair $a=(a^-,a^+)$ consists of two complex functions of the cyclic labels.
Define $A(a)=\sum_k a^-_k\gamma_k$, $D(a)=\sum_k a^+_k\gamma_k^\dagger$,
$\Phi(a)=A(a)+D(a)$ and $\chi(a,b)=\sum_k a^-_kb^+_k$.
The contraction is bilinear; it inserts no complex conjugation.
Let $Q_q=\prod_k(I-\gamma_k^\dagger\gamma_k)$ be the normalized empty-mode projector.

For every four coefficient pairs, the actual finite-matrix trace is
$$
\operatorname{tr}(\Phi(a)\Phi(b)\Phi(c)\Phi(d)Q_q)
=\chi(a,b)\chi(c,d)-\chi(a,c)\chi(b,d)+\chi(a,d)\chi(b,c).
$$

Source: derived here from the concrete matrix CAR and the empty-mode projector.
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3,
(55)–(64), p. 15; §3.1, (66), p. 17)][mbeng2024quantumIsing] gives the Bogoliubov and vacuum
conventions. -/
lemma modeField_four_trace (J h : ℝ) (odd : Bool) (a b c d : Coefficients N) :
    Matrix.trace (modeField J h odd a * modeField J h odd b *
      modeField J h odd c * modeField J h odd d * vacuum J h odd) =
      contraction a b * contraction c d - contraction a c * contraction b d +
        contraction a d * contraction b c := by
  have hz : Matrix.trace (crePart J h odd a * modeField J h odd b *
      modeField J h odd c * modeField J h odd d * vacuum J h odd) = 0 := by
    simpa only [Matrix.mul_assoc] using creation_left_trace J h odd a
      (modeField J h odd b * modeField J h odd c * modeField J h odd d)
  rw [modeField, add_mul, add_mul, add_mul, add_mul, Matrix.trace_add, hz, add_zero,
    annPart_four_vacuum, Matrix.trace_add, Matrix.trace_sub]
  simp only [Matrix.trace_smul, modeField_pair_trace, smul_eq_mul]


/-! ## B. Inverse transformations and actual site Majoranas -/

/-- For $N\ge1$, work on $\mathcal H_N=(\mathbb C^2)^{\otimes N}$ with the Pauli
operators $X_j,Y_j,Z_j$ and $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
For a unit complex number $t$ and cyclic labels $k,j=0,\ldots,N-1$, define
$\phi^t_{kj}=N^{-1/2}t^{-j}e^{-2\pi ijk/N}$ and $d^t_k=\sum_j\phi^t_{kj}c_j$.

For every unit complex $t$ and cyclic site $j$, $c_j=\sum_k\overline{\phi^t_{kj}}d^t_k$.

Source: the finite column-orthogonality proof is derived here. Fourier conventions: [G. B. Mbeng, A.
Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3, (37)–(41), pp.
12–13)][mbeng2024quantumIsing]. -/
lemma site_inverse_coefficients (q : Circle) (j : ZMod N) :
    siteAnnihilation j = ∑ k : ZMod N,
      starRingEnd ℂ (fourierCoefficient q k j) • fourierAnnihilation q k := by
  symm
  calc
    _ = ∑ l : ZMod N,
        (∑ k : ZMod N, starRingEnd ℂ (fourierCoefficient q k j) *
          fourierCoefficient q k l) • siteAnnihilation l := by
      simp only [fourierAnnihilation_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = _ := by simp [coefficient_column_orthogonality]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For $J>0$ and every cyclic momentum $k$, $2u_kv_k=\cos(\theta_k/2)$.

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
lemma mixing_product_critical (J : ℝ) (hJ : 0 < J) (k : ZMod N) :
    2 * mixingCos J J false k * mixingSin J J false k =
      Real.cos (halfMomentum false k) := by
  apply mul_left_cancel₀ (show 4 * J * Real.sin (halfMomentum false k) ≠ 0 by
    exact ne_of_gt (mul_pos (mul_pos (by norm_num) hJ)
      (critical_halfMomentum_sin_pos k)))
  calc
    _ = (bandVector J J false k).im := by
      simpa only [bandEnergy_critical J hJ.le] using energy_sin_coordinate J J false k
    _ = _ := by
      simp only [bandVector, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_zero,
        zero_add, add_zero, mul_one, modePhase_im, Real.sin_two_mul]
      ring

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For $J>0$ and every cyclic momentum $k$, $(u_k+iv_k)^2=\sin(\theta_k/2)+i\cos(\theta_k/2)$.

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
lemma mixing_square_critical (J : ℝ) (hJ : 0 < J) (k : ZMod N) :
    ((mixingCos J J false k : ℂ) + Complex.I * (mixingSin J J false k : ℂ)) ^ 2 =
      (Real.sin (halfMomentum false k) : ℂ) +
        Complex.I * (Real.cos (halfMomentum false k) : ℂ) := by
  have hd := mixing_difference_critical J hJ k
  have hp := mixing_product_critical J hJ k
  apply Complex.ext <;>
    simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, zero_add, one_mul] <;>
    nlinarith [hd, hp]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.

Take $h=J\ge0$. For either sector $q$ and every cyclic momentum $k$, $\arg w_k\ne\pi$.

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
lemma critical_band_arg_ne_pi (J : ℝ) (hJ : 0 ≤ J) (odd : Bool) (k : ZMod N) :
    (bandVector J J odd k).arg ≠ Real.pi := by
  intro ha
  exact not_lt_of_ge (bandVector_re_nonneg_critical J hJ odd k)
    (Complex.arg_eq_pi_iff.mp ha).1

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.

Take $h=J\ge0$ and define $\eta_k=u_kd_{p_q(k)}+iv_kd_k^\dagger$. For either sector and every
momentum, $\eta_k=\gamma_{p_q(k)}$.

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
lemma critical_partner_gamma (J : ℝ) (hJ : 0 ≤ J) (odd : Bool) (k : ZMod N) :
    bogoliubovPartner J J odd k = bogoliubovAnnihilation J J odd (partner odd k) := by
  symm
  rw [bogoliubov_at_partner, ite_eq_right (critical_band_arg_ne_pi J hJ odd k)]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.

Take $h=J\ge0$. For either sector and every cyclic momentum, $v_{p_q(k)}=-v_k$.

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
lemma critical_partner_mixingSin (J : ℝ) (hJ : 0 ≤ J) (odd : Bool) (k : ZMod N) :
    mixingSin J J odd (partner odd k) = -mixingSin J J odd k := by
  simp only [mixingSin, bandVector_partner, Complex.arg_conj,
    ite_eq_right (critical_band_arg_ne_pi J hJ odd k), neg_div, Real.sin_neg]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For $J\ge0$ and every cyclic site $j$,
$$
c_j=\sum_k\overline{\phi_{kj}}(u_k\gamma_k+iv_k\gamma_{p_0(k)}^\dagger).
$$

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
lemma critical_site_inverse (J : ℝ) (hJ : 0 ≤ J) (j : ZMod N) :
    siteAnnihilation j = ∑ k : ZMod N,
      starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k j) •
        ((mixingCos J J false k : ℂ) • bogoliubovAnnihilation J J false k +
          (Complex.I * (mixingSin J J false k : ℂ)) •
            (bogoliubovAnnihilation J J false (partner false k)).conjTranspose) := by
  calc
    _ = ∑ k : ZMod N,
        starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k j) •
          fourierAnnihilation (boundaryTwist N false) k :=
      site_inverse_coefficients (N := N) (boundaryTwist N false) j
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [inverse_bogoliubov, critical_partner_gamma (N := N) J hJ false k]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For $J\ge0$ and every cyclic site $j$, reindexing the creation sum gives
$$
c_j=\sum_k\overline{\phi_{kj}}u_k\gamma_k
-i\sum_k\phi_{kj}v_k\gamma_k^\dagger.
$$

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
lemma critical_site_modes (J : ℝ) (hJ : 0 ≤ J) (j : ZMod N) :
    siteAnnihilation j =
      (∑ k : ZMod N,
        (starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k j) *
          (mixingCos J J false k : ℂ)) • bogoliubovAnnihilation J J false k) +
      ∑ k : ZMod N,
        (fourierCoefficient (boundaryTwist N false) k j *
          (-Complex.I * (mixingSin J J false k : ℂ))) •
            (bogoliubovAnnihilation J J false k).conjTranspose := by
  have hcre :
      (∑ k : ZMod N,
        (starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k j) *
          (Complex.I * (mixingSin J J false k : ℂ))) •
            (bogoliubovAnnihilation J J false (partner false k)).conjTranspose) =
      ∑ k : ZMod N,
        (fourierCoefficient (boundaryTwist N false) k j *
          (-Complex.I * (mixingSin J J false k : ℂ))) •
            (bogoliubovAnnihilation J J false k).conjTranspose := by
    let F : ZMod N → Operator N := fun k =>
      (starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k j) *
        (Complex.I * (mixingSin J J false k : ℂ))) •
          (bogoliubovAnnihilation J J false (partner false k)).conjTranspose
    let e : ZMod N ≃ ZMod N :=
      ⟨partner false, partner false, partner_partner false, partner_partner false⟩
    have hre : (∑ k : ZMod N, F (partner false k)) = ∑ k : ZMod N, F k :=
      Equiv.sum_comp e F
    calc
      _ = ∑ k : ZMod N, F (partner false k) := hre.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [F]
        rw [partner_partner, coefficient_partner_conj,
          critical_partner_mixingSin (N := N) J hJ]
        simp only [Complex.ofReal_neg]
        congr 1
        ring
  calc
    _ = _ := critical_site_inverse (N := N) J hJ j
    _ = _ := by
      simp only [smul_add, smul_smul, Finset.sum_add_distrib]
      rw [hcre]

/-- For $N\ge1$, let $X_j,Y_j,Z_j$ be the Pauli operators on
$\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Put $S_j=\prod_{l<j}Z_l$, $a_j=S_jX_j$, $b_j=S_jY_j$ and
$c_j=(a_j+ib_j)/2$. Site labels are $j=0,\ldots,N-1$.

At each cyclic site, $c_j^\dagger+c_j=a_j$ and $c_j^\dagger-c_j=-ib_j$.

Source: the finite matrix identities are derived here. Jordan–Wigner conventions: [G. B. Mbeng, A.
Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§2, (27)–(33), pp.
10–11)][mbeng2024quantumIsing]. -/
lemma site_majorana_fields (j : ZMod N) :
    siteCreation j + siteAnnihilation j = majoranaX ((ZMod.finEquiv N).symm j) ∧
      siteCreation j - siteAnnihilation j =
        (-Complex.I) • majoranaY ((ZMod.finEquiv N).symm j) := by
  simp only [siteCreation, siteAnnihilation, creation, annihilation]
  constructor <;> module

/-- For $N\ge1$, let $X_j,Y_j,Z_j$ be the Pauli operators on
$\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Put $S_j=\prod_{l<j}Z_l$, $a_j=S_jX_j$, $b_j=S_jY_j$ and
$c_j=(a_j+ib_j)/2$. Site labels are $j=0,\ldots,N-1$.

At each cyclic site, $(c_j^\dagger+c_j)(c_j^\dagger-c_j)=Z_j$.

Source: the finite Pauli normalization is derived here. Observable conventions: [G. B. Mbeng, A.
Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8, (229)–(235), p.
55)][mbeng2024quantumIsing]. -/
lemma site_majorana_product (j : ZMod N) :
    (siteCreation j + siteAnnihilation j) * (siteCreation j - siteAnnihilation j) =
      spinZ ((ZMod.finEquiv N).symm j) := by
  rw [(site_majorana_fields j).1, (site_majorana_fields j).2,
    Matrix.mul_smul, majoranaXY_same, smul_smul]
  simp


/-! ## C. Site contractions and connected matrix traces -/

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

Define the coefficient pair $\alpha_j=(\alpha^-_j,\alpha^+_j)$ for every real $J$ and cyclic site
$j$.

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
noncomputable def aCoefficients (J : ℝ) (j : ZMod N) : Coefficients N :=
  (fun k => starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k j) *
      ((mixingCos J J false k : ℂ) + Complex.I * (mixingSin J J false k : ℂ)),
   fun k => fourierCoefficient (boundaryTwist N false) k j *
      ((mixingCos J J false k : ℂ) - Complex.I * (mixingSin J J false k : ℂ)))

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

Define the coefficient pair $\beta_j=(\beta^-_j,\beta^+_j)$ for every real $J$ and cyclic site $j$.

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
noncomputable def bCoefficients (J : ℝ) (j : ZMod N) : Coefficients N :=
  (fun k => starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k j) *
      (-(mixingCos J J false k : ℂ) + Complex.I * (mixingSin J J false k : ℂ)),
   fun k => fourierCoefficient (boundaryTwist N false) k j *
      ((mixingCos J J false k : ℂ) + Complex.I * (mixingSin J J false k : ℂ)))

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For $J\ge0$ and every cyclic site $j$,
$$
c_j^\dagger=i\sum_k\overline{\phi_{kj}}v_k\gamma_k
+\sum_k\phi_{kj}u_k\gamma_k^\dagger.
$$

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
lemma site_creation_modes (J : ℝ) (hJ : 0 ≤ J) (j : ZMod N) :
    siteCreation j =
      (∑ k : ZMod N,
        (starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k j) *
          (Complex.I * (mixingSin J J false k : ℂ))) •
            bogoliubovAnnihilation J J false k) +
      ∑ k : ZMod N,
        (fourierCoefficient (boundaryTwist N false) k j *
          (mixingCos J J false k : ℂ)) •
            (bogoliubovAnnihilation J J false k).conjTranspose := by
  rw [← site_annihilation_adjoint, critical_site_modes (N := N) J hJ,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, map_mul, map_neg, Complex.conj_conj, Complex.conj_I,
    Complex.conj_ofReal, neg_neg]
  module

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For $J\ge0$ and every cyclic site $j$, $\Phi(\alpha_j)=A_j=c_j^\dagger+c_j$.

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
lemma a_modes (J : ℝ) (hJ : 0 ≤ J) (j : ZMod N) :
    modeField J J false (aCoefficients J j) = siteCreation j + siteAnnihilation j := by
  rw [site_creation_modes (N := N) J hJ, critical_site_modes (N := N) J hJ]
  simp only [modeField, annPart, crePart, aCoefficients, mul_add, mul_sub,
    add_smul, sub_smul, neg_mul, mul_neg, neg_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  module

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For $J\ge0$ and every cyclic site $j$, $\Phi(\beta_j)=B_j=c_j^\dagger-c_j$.

Source: the finite matrix identity is derived here. The inverse transformation is discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§3.1.2,
(82)–(83), p. 21)][mbeng2024quantumIsing]. -/
lemma b_modes (J : ℝ) (hJ : 0 ≤ J) (j : ZMod N) :
    modeField J J false (bCoefficients J j) = siteCreation j - siteAnnihilation j := by
  rw [site_creation_modes (N := N) J hJ, critical_site_modes (N := N) J hJ]
  simp only [modeField, annPart, crePart, bCoefficients, mul_add,
    mul_neg, neg_mul, add_smul, neg_smul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  module

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For every real $J$ and cyclic sites $i,j$, $\chi(\alpha_i,\alpha_j)=\delta_{ij}$, where
$\delta_{ij}$ is one for equal sites and zero otherwise.

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma contraction_aa (J : ℝ) (i j : ZMod N) :
    contraction (aCoefficients J i) (aCoefficients J j) =
      if i = j then (1 : ℂ) else 0 := by
  unfold contraction aCoefficients
  calc
    _ = ∑ k : ZMod N,
        starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k i) *
          fourierCoefficient (boundaryTwist N false) k j := by
      apply Finset.sum_congr rfl
      intro k _
      have hn : (mixingCos J J false k : ℂ) ^ 2 +
          (mixingSin J J false k : ℂ) ^ 2 = 1 := by
        exact_mod_cast mixing_normalization J J false k
      have hp : ((mixingCos J J false k : ℂ) +
          Complex.I * (mixingSin J J false k : ℂ)) *
          ((mixingCos J J false k : ℂ) -
            Complex.I * (mixingSin J J false k : ℂ)) = 1 := by
        calc
          _ = (mixingCos J J false k : ℂ) ^ 2 -
              Complex.I ^ 2 * (mixingSin J J false k : ℂ) ^ 2 := by ring
          _ = _ := by rw [Complex.I_sq]; simpa using hn
      calc
        _ = (starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k i) *
            fourierCoefficient (boundaryTwist N false) k j) *
            (((mixingCos J J false k : ℂ) + Complex.I * (mixingSin J J false k : ℂ)) *
              ((mixingCos J J false k : ℂ) - Complex.I * (mixingSin J J false k : ℂ))) := by
          ring
        _ = _ := by rw [hp, mul_one]
    _ = _ := coefficient_column_orthogonality (boundaryTwist N false) i j

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For every real $J$ and cyclic sites $i,j$, $\chi(\beta_i,\beta_j)=-\delta_{ij}$, where $\delta_{ij}$
is one for equal sites and zero otherwise.

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma contraction_bb (J : ℝ) (i j : ZMod N) :
    contraction (bCoefficients J i) (bCoefficients J j) =
      -(if i = j then (1 : ℂ) else 0) := by
  calc
    _ = -contraction (aCoefficients J i) (aCoefficients J j) := by
      unfold contraction aCoefficients bCoefficients
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [contraction_aa]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For $J>0$ and cyclic sites $i,j$,
$$
\chi(\alpha_i,\beta_j)=\sum_k\overline{\phi_{ki}}\phi_{kj}
\bigl(\sin(\theta_k/2)+i\cos(\theta_k/2)\bigr).
$$

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma contraction_ab_sum (J : ℝ) (hJ : 0 < J) (i j : ZMod N) :
    contraction (aCoefficients J i) (bCoefficients J j) =
      ∑ k : ZMod N,
        (starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k i) *
          fourierCoefficient (boundaryTwist N false) k j) *
          ((Real.sin (halfMomentum false k) : ℂ) +
            Complex.I * (Real.cos (halfMomentum false k) : ℂ)) := by
  unfold contraction aCoefficients bCoefficients
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k i) *
          fourierCoefficient (boundaryTwist N false) k j) *
          ((mixingCos J J false k : ℂ) + Complex.I * (mixingSin J J false k : ℂ)) ^ 2 := by
      ring
    _ = _ := by rw [mixing_square_critical J hJ]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For $J\ge0$ and cyclic sites $i,j$, $\chi(\beta_i,\alpha_j)=-\chi(\alpha_j,\beta_i)$.

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma contraction_ba (J : ℝ) (hJ : 0 ≤ J) (i j : ZMod N) :
    contraction (bCoefficients J i) (aCoefficients J j) =
      -contraction (aCoefficients J j) (bCoefficients J i) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← modeField_pair_trace J J false, ← modeField_pair_trace J J false,
    ← Matrix.trace_add, ← add_mul]
  have hc : modeField J J false (bCoefficients J i) *
        modeField J J false (aCoefficients J j) +
      modeField J J false (aCoefficients J j) *
        modeField J J false (bCoefficients J i) = 0 := by
    rw [b_modes J hJ, a_modes J hJ, (site_majorana_fields i).2,
      (site_majorana_fields j).1]
    have h := majoranaXY_car ((ZMod.finEquiv N).symm j) ((ZMod.finEquiv N).symm i)
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, add_comm, h, smul_zero]
  rw [hc, zero_mul, Matrix.trace_zero]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.
Here $Q$ has trace one. For $N\ge2$ and $J>0$, it is a ground density of the original
periodic spin Hamiltonian
$$
H=-J\left(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\right)-J\sum_j Z_j.
$$
Both bonds of the two-site ring are retained. Set
$C^{AA}_{ij}=\chi(\alpha_i,\alpha_j)$, $C^{BB}_{ij}=\chi(\beta_i,\beta_j)$,
$K_{ij}=\chi(\alpha_i,\beta_j)$ and $L_{ij}=\chi(\beta_i,\alpha_j)$;
$\delta_{ij}$ is one when the cyclic sites coincide and zero otherwise.

For $J\ge0$ and every cyclic site $i$, $\operatorname{tr}(Z_iQ)=K_{ii}$.

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma actual_z_trace (J : ℝ) (hJ : 0 ≤ J) (i : ZMod N) :
    Matrix.trace (spinZ ((ZMod.finEquiv N).symm i) * vacuum J J false) =
      contraction (aCoefficients J i) (bCoefficients J i) := by
  rw [← site_majorana_product i, ← a_modes J hJ, ← b_modes J hJ]
  exact modeField_pair_trace J J false _ _

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.
Here $Q$ has trace one. For $N\ge2$ and $J>0$, it is a ground density of the original
periodic spin Hamiltonian
$$
H=-J\left(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\right)-J\sum_j Z_j.
$$
Both bonds of the two-site ring are retained. Set
$C^{AA}_{ij}=\chi(\alpha_i,\alpha_j)$, $C^{BB}_{ij}=\chi(\beta_i,\beta_j)$,
$K_{ij}=\chi(\alpha_i,\beta_j)$ and $L_{ij}=\chi(\beta_i,\alpha_j)$;
$\delta_{ij}$ is one when the cyclic sites coincide and zero otherwise.

For $J\ge0$ and any two cyclic sites, including coincidence,
$$
\operatorname{tr}(Z_iZ_jQ)=K_{ii}K_{jj}-C^{AA}_{ij}C^{BB}_{ij}+K_{ij}L_{ij}.
$$

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma actual_zz_trace (J : ℝ) (hJ : 0 ≤ J) (i j : ZMod N) :
    Matrix.trace (spinZ ((ZMod.finEquiv N).symm i) *
      spinZ ((ZMod.finEquiv N).symm j) * vacuum J J false) =
      contraction (aCoefficients J i) (bCoefficients J i) *
        contraction (aCoefficients J j) (bCoefficients J j) -
      contraction (aCoefficients J i) (aCoefficients J j) *
        contraction (bCoefficients J i) (bCoefficients J j) +
      contraction (aCoefficients J i) (bCoefficients J j) *
        contraction (bCoefficients J i) (aCoefficients J j) := by
  rw [← site_majorana_product i, ← site_majorana_product j,
    ← a_modes J hJ i, ← b_modes J hJ i, ← a_modes J hJ j, ← b_modes J hJ j,
    ← Matrix.mul_assoc]
  exact modeField_four_trace J J false _ _ _ _

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.
Here $Q$ has trace one. For $N\ge2$ and $J>0$, it is a ground density of the original
periodic spin Hamiltonian
$$
H=-J\left(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\right)-J\sum_j Z_j.
$$
Both bonds of the two-site ring are retained. Set
$C^{AA}_{ij}=\chi(\alpha_i,\alpha_j)$, $C^{BB}_{ij}=\chi(\beta_i,\beta_j)$,
$K_{ij}=\chi(\alpha_i,\beta_j)$ and $L_{ij}=\chi(\beta_i,\alpha_j)$;
$\delta_{ij}$ is one when the cyclic sites coincide and zero otherwise.

For $J\ge0$ and any two cyclic sites, including coincidence,
$$
\operatorname{tr}(Z_iZ_jQ)-\operatorname{tr}(Z_iQ)\operatorname{tr}(Z_jQ)
=\delta_{ij}-K_{ij}K_{ji}.
$$

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma actual_covariance_trace (J : ℝ) (hJ : 0 ≤ J) (i j : ZMod N) :
    Matrix.trace (spinZ ((ZMod.finEquiv N).symm i) *
        spinZ ((ZMod.finEquiv N).symm j) * vacuum J J false) -
      Matrix.trace (spinZ ((ZMod.finEquiv N).symm i) * vacuum J J false) *
        Matrix.trace (spinZ ((ZMod.finEquiv N).symm j) * vacuum J J false) =
      (if i = j then (1 : ℂ) else 0) -
        contraction (aCoefficients J i) (bCoefficients J j) *
          contraction (aCoefficients J j) (bCoefficients J i) := by
  rw [actual_zz_trace J hJ, actual_z_trace J hJ, actual_z_trace J hJ,
    contraction_aa, contraction_bb, contraction_ba J hJ]
  split_ifs <;> ring


/-! ## D. Odd antiperiodic finite trigonometric sums -/

/-- Let $N\ge1$ be an integer and, for every integer $r$, put
$\omega_N(r)=(2r-1)\pi/(2N)$. All sums below have exactly $N$ terms.

Define the real angle $\omega_N(r)=(2r-1)\pi/(2N)$ for every integer $r$.

Source: derived here from the finite geometric sum and the odd antiperiodic angles. -/
noncomputable def oddAngle (N : ℕ) (r : ℤ) : ℝ :=
  (2 * (r : ℝ) - 1) * Real.pi / (2 * N)

/-- Let $N\ge1$ be an integer and, for every integer $r$, put
$\omega_N(r)=(2r-1)\pi/(2N)$. All sums below have exactly $N$ terms.

For every integer $r$, $\cos(N\omega_N(r))=0$ and $\sin^2(N\omega_N(r))=1$.

Source: derived here from the finite geometric sum and the odd antiperiodic angles. -/
lemma odd_endpoint (r : ℤ) :
    Real.cos ((N : ℝ) * oddAngle N r) = 0 ∧
      Real.sin ((N : ℝ) * oddAngle N r) ^ 2 = 1 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have he : (N : ℝ) * oddAngle N r = (r : ℝ) * Real.pi - Real.pi / 2 := by
    unfold oddAngle
    field_simp
  have hs : Real.cos ((r : ℝ) * Real.pi) ^ 2 = 1 := by
    simpa using Real.sin_sq_add_cos_sq ((r : ℝ) * Real.pi)
  rw [he]
  constructor
  · simp [Real.cos_sub, Real.sin_int_mul_pi]
  · simpa [Real.sin_sub, Real.sin_int_mul_pi] using hs

/-- Let $N\ge1$ be an integer and, for every integer $r$, put
$\omega_N(r)=(2r-1)\pi/(2N)$. All sums below have exactly $N$ terms.

For every integer $r$, $\sin\omega_N(r)\ne0$.

Source: derived here from the finite geometric sum and the odd antiperiodic angles. -/
lemma odd_angle_sin_ne_zero (r : ℤ) : Real.sin (oddAngle N r) ≠ 0 := by
  intro hz
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hz
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have he : ((2 * r - 1 : ℤ) : ℝ) = (2 * ((N : ℤ) * m) : ℤ) := by
    unfold oddAngle at hm
    have hmul : (2 * (r : ℝ) - 1) * Real.pi =
        ((m : ℝ) * Real.pi) * (2 * (N : ℝ)) := by
      exact (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hn)).mp hm.symm
    have hc : (2 * (r : ℝ) - 1) * Real.pi =
        (2 * ((N : ℝ) * (m : ℝ))) * Real.pi := by
      nlinarith [hmul]
    have hc := mul_right_cancel₀ Real.pi_ne_zero hc
    push_cast
    exact hc
  have hi : 2 * r - 1 = 2 * ((N : ℤ) * m) := by exact_mod_cast he
  omega

/-- Let $N\ge1$ be an integer and, for every integer $r$, put
$\omega_N(r)=(2r-1)\pi/(2N)$. All sums below have exactly $N$ terms.

For every integer $r$, $\sum_{k=0}^{N-1}\sin((2k+1)\omega_N(r))=1/\sin\omega_N(r)$.

Source: derived here from the finite geometric sum and the odd antiperiodic angles. -/
lemma odd_sine_sum (r : ℤ) :
    (∑ k ∈ Finset.range N, Real.sin ((2 * (k : ℝ) + 1) * oddAngle N r)) =
      1 / Real.sin (oddAngle N r) := by
  let t := oddAngle N r
  have h := Real.sin_mul_sum_sin N (2 * t) t
  have hhalf : 2 * t / 2 = t := by ring
  have hN : (N : ℝ) * (2 * t) / 2 = (N : ℝ) * t := by ring
  have hend : ((N : ℝ) - 1) * (2 * t) / 2 + t = (N : ℝ) * t := by ring
  have hterm (k : ℕ) : 2 * t * (k : ℝ) + t = (2 * (k : ℝ) + 1) * t := by ring
  simp only [hhalf, hN, hend, hterm] at h
  have hs : Real.sin t *
      (∑ k ∈ Finset.range N, Real.sin ((2 * (k : ℝ) + 1) * t)) = 1 := by
    rw [h, ← pow_two]
    exact (odd_endpoint (N := N) r).2
  apply (eq_div_iff (odd_angle_sin_ne_zero (N := N) r)).mpr
  simpa only [mul_comm] using hs

/-- Let $N\ge1$ be an integer and, for every integer $r$, put
$\omega_N(r)=(2r-1)\pi/(2N)$. All sums below have exactly $N$ terms.

For every integer $r$, $\sum_{k=0}^{N-1}\cos((2k+1)\omega_N(r))=0$.

Source: derived here from the finite geometric sum and the odd antiperiodic angles. -/
lemma odd_cosine_sum (r : ℤ) :
    (∑ k ∈ Finset.range N, Real.cos ((2 * (k : ℝ) + 1) * oddAngle N r)) = 0 := by
  let t := oddAngle N r
  have h := Real.sin_mul_sum_cos N (2 * t) t
  have hhalf : 2 * t / 2 = t := by ring
  have hN : (N : ℝ) * (2 * t) / 2 = (N : ℝ) * t := by ring
  have hend : ((N : ℝ) - 1) * (2 * t) / 2 + t = (N : ℝ) * t := by ring
  have hterm (k : ℕ) : 2 * t * (k : ℝ) + t = (2 * (k : ℝ) + 1) * t := by ring
  simp only [hhalf, hN, hend, hterm] at h
  have hc : Real.cos ((N : ℝ) * t) = 0 := (odd_endpoint (N := N) r).1
  rw [hc, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (odd_angle_sin_ne_zero (N := N) r)


/-! ## E. Finite mixed contraction and both seam signs -/

/-- Let $N\ge1$. For cyclic labels $k,j$, represented by $\hat k,\hat j\in\{0,\ldots,N-1\}$,
put $\theta_k=(2\hat k+1)\pi/N$, $\phi_{kj}=N^{-1/2}e^{-i\hat j\theta_k}$ and
$\omega_N(d)=(2d-1)\pi/(2N)$ for integers $d$.

For any cyclic labels $i,j,k$,
$$
\overline{\phi_{ki}}\phi_{kj}\bigl(\sin(\theta_k/2)+i\cos(\theta_k/2)\bigr)
=\frac{i}{N}e^{i(2\hat k+1)\omega_N(\hat i-\hat j)}.
$$

Source: derived here from the finite geometric sum and the odd antiperiodic angles. -/
lemma mixed_phase_kernel (i j k : ZMod N) :
    (starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k i) *
      fourierCoefficient (boundaryTwist N false) k j) *
      ((Real.sin (halfMomentum false k) : ℂ) +
        Complex.I * (Real.cos (halfMomentum false k) : ℂ)) =
    (Complex.I / (N : ℂ)) * Complex.exp
      (((2 * (k.val : ℝ) + 1) *
        oddAngle N ((i.val : ℤ) - (j.val : ℤ)) : ℝ) * Complex.I) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  let t := halfMomentum false k
  let z : ℂ := (2 * t : ℝ) * Complex.I
  have hr : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hc : starRingEnd ℂ (fourierCoefficient (boundaryTwist N false) k i) *
      fourierCoefficient (boundaryTwist N false) k j =
      (N : ℂ)⁻¹ * (Complex.exp ((i.val : ℂ) * z) *
        Complex.exp ((j.val : ℂ) * (-z))) := by
    simp only [coefficient_phase, map_mul, map_pow, map_inv₀,
      Complex.conj_ofReal, modePhase_conj, inv_inv]
    rw [modePhase_eq_exp, ← Complex.exp_neg,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    calc
      _ = ((Real.sqrt N : ℂ)⁻¹) ^ 2 *
          (Complex.exp ((i.val : ℂ) * z) * Complex.exp ((j.val : ℂ) * (-z))) := by
        ring
      _ = _ := by rw [inv_pow, hr]
  have hs : (Real.sin t : ℂ) + Complex.I * (Real.cos t : ℂ) =
      Complex.I * Complex.exp (-(t : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring_nf
    rw [Complex.I_sq]
    ring
  have ha : (i.val : ℂ) * z + (j.val : ℂ) * (-z) +
      -(t : ℂ) * Complex.I =
      (((2 * (k.val : ℝ) + 1) *
        oddAngle N ((i.val : ℤ) - (j.val : ℤ)) : ℝ) * Complex.I) := by
    dsimp [z, t, halfMomentum, halfAngle, oddAngle]
    push_cast
    field_simp
    ring
  calc
    _ = (N : ℂ)⁻¹ * (Complex.exp ((i.val : ℂ) * z) *
          Complex.exp ((j.val : ℂ) * (-z))) *
          (Complex.I * Complex.exp (-(t : ℂ) * Complex.I)) := by rw [hc, hs]
    _ = (Complex.I / (N : ℂ)) * Complex.exp
        ((i.val : ℂ) * z + (j.val : ℂ) * (-z) + -(t : ℂ) * Complex.I) := by
      rw [Complex.exp_add, Complex.exp_add]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [ha]

/-- Let $N\ge1$ be an integer and, for every integer $r$, put
$\omega_N(r)=(2r-1)\pi/(2N)$. All sums below have exactly $N$ terms.

For every integer $r$, $\sum_{k=0}^{N-1}e^{i(2k+1)\omega_N(r)}=i/\sin\omega_N(r)$.

Source: derived here from the finite geometric sum and the odd antiperiodic angles. -/
lemma odd_exponential_sum (r : ℤ) :
    (∑ k : ZMod N, Complex.exp
      (((2 * (k.val : ℝ) + 1) * oddAngle N r : ℝ) * Complex.I)) =
      Complex.I * ((1 / Real.sin (oddAngle N r) : ℝ) : ℂ) := by
  have hre : (∑ k : ZMod N, Complex.exp
      (((2 * (k.val : ℝ) + 1) * oddAngle N r : ℝ) * Complex.I)) =
      ∑ k ∈ Finset.range N, Complex.exp
        (((2 * (k : ℝ) + 1) * oddAngle N r : ℝ) * Complex.I) := by
    apply Finset.sum_bij (fun k _ => k.val)
    · intro k _
      exact Finset.mem_range.mpr k.val_lt
    · intro a _ b _ hab
      calc
        a = (a.val : ZMod N) := (ZMod.natCast_zmod_val a).symm
        _ = b := by rw [hab, ZMod.natCast_zmod_val]
    · intro n hn
      refine ⟨(n : ZMod N), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
    · intro k _
      rfl
  have he (x : ℝ) : Complex.exp ((x : ℂ) * Complex.I) =
      (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [hre]
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc : (∑ k ∈ Finset.range N,
      (Real.cos ((2 * (k : ℝ) + 1) * oddAngle N r) : ℂ)) = 0 := by
    exact_mod_cast odd_cosine_sum (N := N) r
  have hs : (∑ k ∈ Finset.range N,
      (Real.sin ((2 * (k : ℝ) + 1) * oddAngle N r) : ℂ)) =
      ((1 / Real.sin (oddAngle N r) : ℝ) : ℂ) := by
    exact_mod_cast odd_sine_sum (N := N) r
  rw [hc, hs, zero_add]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.

For $J>0$, let $\hat i,\hat j\in\{0,\ldots,N-1\}$ be the integer representatives of cyclic sites.
With $\omega_N(d)=(2d-1)\pi/(2N)$, the exact finite mixed contraction is
$$
\chi(\alpha_i,\beta_j)=-\frac{1}{N\sin\omega_N(\hat i-\hat j)}.
$$
The integer difference is retained, including its antiperiodic seam sign.

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma mixed_contraction_finite (J : ℝ) (hJ : 0 < J) (i j : ZMod N) :
    contraction (aCoefficients J i) (bCoefficients J j) =
      -(1 : ℂ) / ((N : ℂ) *
        (Real.sin (oddAngle N ((i.val : ℤ) - (j.val : ℤ))) : ℂ)) := by
  rw [contraction_ab_sum J hJ]
  simp_rw [mixed_phase_kernel]
  rw [← Finset.mul_sum, odd_exponential_sum]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs : (Real.sin (oddAngle N ((i.val : ℤ) - (j.val : ℤ))) : ℂ) ≠ 0 := by
    exact_mod_cast odd_angle_sin_ne_zero (N := N) ((i.val : ℤ) - (j.val : ℤ))
  push_cast
  field_simp
  norm_num [Complex.I_sq]
  ring


/-! ## F. Actual original-spin covariance -/

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.
Here $Q$ has trace one. For $N\ge2$ and $J>0$, it is a ground density of the original
periodic spin Hamiltonian
$$
H=-J\left(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\right)-J\sum_j Z_j.
$$
Both bonds of the two-site ring are retained. Set
$C^{AA}_{ij}=\chi(\alpha_i,\alpha_j)$, $C^{BB}_{ij}=\chi(\beta_i,\beta_j)$,
$K_{ij}=\chi(\alpha_i,\beta_j)$ and $L_{ij}=\chi(\beta_i,\alpha_j)$;
$\delta_{ij}$ is one when the cyclic sites coincide and zero otherwise.

For $J>0$ and every cyclic site $i$, $\operatorname{tr}(Z_iQ)=1/[N\sin(\pi/(2N))]$, as an equality
of complex numbers.

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma actual_z_mean_complex (J : ℝ) (hJ : 0 < J) (i : ZMod N) :
    Matrix.trace (spinZ ((ZMod.finEquiv N).symm i) * vacuum J J false) =
      ((1 / ((N : ℝ) * Real.sin (halfAngle N)) : ℝ) : ℂ) := by
  rw [actual_z_trace J hJ.le, mixed_contraction_finite J hJ, sub_self]
  have he : oddAngle N 0 = -halfAngle N := by
    unfold oddAngle halfAngle
    norm_num
    ring
  rw [he, Real.sin_neg, Complex.ofReal_neg, mul_neg, div_neg]
  simp only [neg_div, neg_neg]
  push_cast
  rfl

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.
Here $Q$ has trace one. For $N\ge2$ and $J>0$, it is a ground density of the original
periodic spin Hamiltonian
$$
H=-J\left(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\right)-J\sum_j Z_j.
$$
Both bonds of the two-site ring are retained. Set
$C^{AA}_{ij}=\chi(\alpha_i,\alpha_j)$, $C^{BB}_{ij}=\chi(\beta_i,\beta_j)$,
$K_{ij}=\chi(\alpha_i,\beta_j)$ and $L_{ij}=\chi(\beta_i,\alpha_j)$;
$\delta_{ij}$ is one when the cyclic sites coincide and zero otherwise.

For $J>0$ and every cyclic site $i$, $\operatorname{Re}\operatorname{tr}(Z_iQ)=1/[N\sin(\pi/(2N))]$.

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma actual_z_mean_real (J : ℝ) (hJ : 0 < J) (i : ZMod N) :
    (Matrix.trace (spinZ ((ZMod.finEquiv N).symm i) * vacuum J J false)).re =
      1 / ((N : ℝ) * Real.sin (halfAngle N)) := by
  rw [actual_z_mean_complex J hJ, Complex.ofReal_re]

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.
Here $Q$ has trace one. For $N\ge2$ and $J>0$, it is a ground density of the original
periodic spin Hamiltonian
$$
H=-J\left(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\right)-J\sum_j Z_j.
$$
Both bonds of the two-site ring are retained. Set
$C^{AA}_{ij}=\chi(\alpha_i,\alpha_j)$, $C^{BB}_{ij}=\chi(\beta_i,\beta_j)$,
$K_{ij}=\chi(\alpha_i,\beta_j)$ and $L_{ij}=\chi(\beta_i,\alpha_j)$;
$\delta_{ij}$ is one when the cyclic sites coincide and zero otherwise.

For $J>0$, let $\hat i,\hat j\in\{0,\ldots,N-1\}$ be the integer representatives
of two cyclic sites. Define $g_N(d)=-1/[N\sin((2d-1)\pi/(2N))]$ for integers $d$.
The all-site real connected covariance is
$$
\operatorname{Re}\operatorname{tr}(Z_iZ_jQ)
-\operatorname{Re}\operatorname{tr}(Z_iQ)\operatorname{Re}\operatorname{tr}(Z_jQ)
=\delta_{ij}-g_N(\hat i-\hat j)g_N(\hat j-\hat i).
$$
The formula includes coincident sites and retains both lifted differences.

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma actual_covariance_real_general (J : ℝ) (hJ : 0 < J) (i j : ZMod N) :
    (Matrix.trace (spinZ ((ZMod.finEquiv N).symm i) *
        spinZ ((ZMod.finEquiv N).symm j) * vacuum J J false)).re -
      (Matrix.trace (spinZ ((ZMod.finEquiv N).symm i) * vacuum J J false)).re *
        (Matrix.trace (spinZ ((ZMod.finEquiv N).symm j) * vacuum J J false)).re =
      (if i = j then (1 : ℝ) else 0) -
        (-1 / ((N : ℝ) * Real.sin (oddAngle N ((i.val : ℤ) - (j.val : ℤ))))) *
          (-1 / ((N : ℝ) * Real.sin (oddAngle N ((j.val : ℤ) - (i.val : ℤ))))) := by
  have hm (a b : ZMod N) : contraction (aCoefficients J a) (bCoefficients J b) =
      ((-1 / ((N : ℝ) * Real.sin (oddAngle N ((a.val : ℤ) - (b.val : ℤ)))) : ℝ) : ℂ) := by
    rw [mixed_contraction_finite J hJ]
    push_cast
    rfl
  have h := congrArg Complex.re (actual_covariance_trace J hJ.le i j)
  rw [actual_z_mean_complex J hJ i, actual_z_mean_complex J hJ j, hm i j, hm j i] at h
  rw [actual_z_mean_real J hJ i, actual_z_mean_real J hJ j]
  by_cases hij : i = j <;>
    simpa only [hij, ↓reduceIte, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,
    ite_apply, Complex.one_re, Complex.zero_re, zero_mul, mul_zero, sub_zero] using h

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.
Here $Q$ has trace one. For $N\ge2$ and $J>0$, it is a ground density of the original
periodic spin Hamiltonian
$$
H=-J\left(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\right)-J\sum_j Z_j.
$$
Both bonds of the two-site ring are retained. Set
$C^{AA}_{ij}=\chi(\alpha_i,\alpha_j)$, $C^{BB}_{ij}=\chi(\beta_i,\beta_j)$,
$K_{ij}=\chi(\alpha_i,\beta_j)$ and $L_{ij}=\chi(\beta_i,\alpha_j)$;
$\delta_{ij}$ is one when the cyclic sites coincide and zero otherwise.

For $J>0$ and an integer distance $1\le r<N$, the distinct-site real covariance is
$$
\operatorname{Re}\operatorname{tr}(Z_0Z_rQ)
-\operatorname{Re}\operatorname{tr}(Z_0Q)\operatorname{Re}\operatorname{tr}(Z_rQ)
=\frac{1}{N^2\sin((2r-1)\pi/(2N))\sin((2r+1)\pi/(2N))}.
$$

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma critical_connected_covariance (J : ℝ) (hJ : 0 < J) (r : ℕ) (hr : 0 < r) (hrN : r < N) :
    (Matrix.trace (spinZ ((ZMod.finEquiv N).symm (0 : ZMod N)) *
        spinZ ((ZMod.finEquiv N).symm (r : ZMod N)) * vacuum J J false)).re -
      (Matrix.trace (spinZ ((ZMod.finEquiv N).symm (0 : ZMod N)) * vacuum J J false)).re *
        (Matrix.trace (spinZ ((ZMod.finEquiv N).symm (r : ZMod N)) * vacuum J J false)).re =
      1 / ((N : ℝ) ^ 2 * Real.sin ((2 * (r : ℝ) - 1) * Real.pi / (2 * N)) *
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * N))) := by
  have hzero : (0 : ZMod N).val = 0 := by simp
  have hval : (r : ZMod N).val = r := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrN]
  have hne : (0 : ZMod N) ≠ (r : ZMod N) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [hzero, hval] at hv
    omega
  rw [actual_covariance_real_general J hJ, ite_eq_right hne, hzero, hval]
  simp only [Nat.cast_zero, zero_sub, sub_zero]
  have ha : oddAngle N (-(r : ℤ)) = -((2 * (r : ℝ) + 1) * Real.pi / (2 * N)) := by
    unfold oddAngle
    push_cast
    ring
  have hb : oddAngle N (r : ℤ) = (2 * (r : ℝ) - 1) * Real.pi / (2 * N) := by
    unfold oddAngle
    push_cast
    rfl
  rw [ha, hb, Real.sin_neg]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
  ring


/-! ## G. Two successive limits of the physical observable -/

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.
Here $Q$ has trace one. For $N\ge2$ and $J>0$, it is a ground density of the original
periodic spin Hamiltonian
$$
H=-J\left(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\right)-J\sum_j Z_j.
$$
Both bonds of the two-site ring are retained. Set
$C^{AA}_{ij}=\chi(\alpha_i,\alpha_j)$, $C^{BB}_{ij}=\chi(\beta_i,\beta_j)$,
$K_{ij}=\chi(\alpha_i,\beta_j)$ and $L_{ij}=\chi(\beta_i,\alpha_j)$;
$\delta_{ij}$ is one when the cyclic sites coincide and zero otherwise.

For every real $J$, $N\ge1$ and nonnegative integer $r$, let $\bar r$ denote $r$ modulo $N$.
Define the actual finite-spin covariance
$$
C_N^J(r)=\operatorname{Re}\operatorname{tr}(Z_0Z_{\bar r}Q)
-\operatorname{Re}\operatorname{tr}(Z_0Q)\operatorname{Re}\operatorname{tr}(Z_{\bar r}Q).
$$

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
noncomputable def criticalConnectedCovariance (J : ℝ) (N : ℕ) [NeZero N] (r : ℕ) : ℝ :=
  (Matrix.trace (spinZ ((ZMod.finEquiv N).symm (0 : ZMod N)) *
      spinZ ((ZMod.finEquiv N).symm (r : ZMod N)) * vacuum J J false)).re -
    (Matrix.trace (spinZ ((ZMod.finEquiv N).symm (0 : ZMod N)) * vacuum J J false)).re *
      (Matrix.trace (spinZ ((ZMod.finEquiv N).symm (r : ZMod N)) * vacuum J J false)).re

/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.
Here $Q$ has trace one. For $N\ge2$ and $J>0$, it is a ground density of the original
periodic spin Hamiltonian
$$
H=-J\left(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\right)-J\sum_j Z_j.
$$
Both bonds of the two-site ring are retained. Set
$C^{AA}_{ij}=\chi(\alpha_i,\alpha_j)$, $C^{BB}_{ij}=\chi(\beta_i,\beta_j)$,
$K_{ij}=\chi(\alpha_i,\beta_j)$ and $L_{ij}=\chi(\beta_i,\alpha_j)$;
$\delta_{ij}$ is one when the cyclic sites coincide and zero otherwise.

For fixed $J>0$ and fixed positive integer $r$, put
$C_N^J(r)=\operatorname{Re}\operatorname{tr}(Z_0Z_{r\bmod N}Q)
-\operatorname{Re}\operatorname{tr}(Z_0Q)\operatorname{Re}\operatorname{tr}(Z_{r\bmod N}Q)$.
The sequence of actual finite-spin covariances satisfies
$$
\lim_{n\to\infty}C_{n+2}^J(r)=\frac{4}{\pi^2(4r^2-1)}.
$$
The distinct-site condition holds eventually in this fixed-distance limit.

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma critical_connected_covariance_tendsto (J : ℝ) (hJ : 0 < J) (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => criticalConnectedCovariance J (n + 2) r) atTop
      (𝓝 (4 / (Real.pi ^ 2 * (4 * (r : ℝ) ^ 2 - 1)))) := by
  have hscaled (a : ℝ) (ha : 0 < a) :
      Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * Real.sin (a / (n + 2 : ℕ)))
        atTop (𝓝 a) := by
    have hz : Tendsto (fun n : ℕ => a / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat a)
    have hp : Tendsto (fun n : ℕ => a / ((n + 2 : ℕ) : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hz, Eventually.of_forall fun n => ?_⟩
      exact ne_of_gt (div_pos ha (by positivity))
    have hs := Real.tendsto_sin_div_nhdsNE_zero.comp hp
    have ht := (tendsto_const_nhds (x := a)).mul hs
    convert ht using 1
    · ext n
      have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Function.comp_apply]
      field_simp [ha.ne', hn]
    · simp
  let am : ℝ := (2 * (r : ℝ) - 1) * Real.pi / 2
  let ap : ℝ := (2 * (r : ℝ) + 1) * Real.pi / 2
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.succ_le_iff.mpr hr)
  have ham : 0 < am := by
    dsimp [am]
    exact div_pos (mul_pos (by linarith) Real.pi_pos) (by norm_num)
  have hap : 0 < ap := by
    dsimp [ap]
    exact div_pos (mul_pos (by linarith) Real.pi_pos) (by norm_num)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((hscaled am ham).mul (hscaled ap hap)) (mul_ne_zero ham.ne' hap.ne')
  have hf : Tendsto (fun n : ℕ =>
      1 / (((n + 2 : ℕ) : ℝ) ^ 2 *
        Real.sin ((2 * (r : ℝ) - 1) * Real.pi / (2 * (n + 2 : ℕ))) *
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (n + 2 : ℕ)))))
      atTop (𝓝 (4 / (Real.pi ^ 2 * (4 * (r : ℝ) ^ 2 - 1)))) := by
    convert ht using 1
    · ext n
      dsimp [am, ap]
      rw [div_div, div_div]
      congr 1
      ring_nf
    · dsimp [am, ap]
      have hd : 4 * (r : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [Real.pi_ne_zero, hd]
      ring
  have heq : (fun n : ℕ => criticalConnectedCovariance J (n + 2) r) =ᶠ[atTop]
      (fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ) ^ 2 *
        Real.sin ((2 * (r : ℝ) - 1) * Real.pi / (2 * (n + 2 : ℕ))) *
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (n + 2 : ℕ))))) := by
    filter_upwards [eventually_ge_atTop r] with n hn
    exact critical_connected_covariance (N := n + 2) J hJ r hr (by omega)
  exact hf.congr' heq.symm


/-- For $N\ge1$, use the complex spin space $\mathcal H_N=(\mathbb C^2)^{\otimes N}$.
Let $X_j,Y_j,Z_j$ be the Pauli operators on site $j$, with $Z_j=+1$ on $|0\rangle$,
and set $c_j=\frac12(\prod_{l<j}Z_l)(X_j+iY_j)$.
Site and momentum labels are the cyclic integers $0,\ldots,N-1$.
For real $J,h$ and $q\in\{0,1\}$, put $\theta_k=(2k+1)\pi/N$ if $q=0$ and
$\theta_k=2k\pi/N$ if $q=1$, $\phi_{kj}=N^{-1/2}e^{-ij\theta_k}$ and
$d_k=\sum_j\phi_{kj}c_j$. The partner is $p_0(k)=-k-1$ or $p_1(k)=-k$, modulo $N$.
Write $w_k=2(h-J\cos\theta_k)+2iJ\sin\theta_k$, $u_k=\cos(\arg w_k/2)$,
$v_k=\sin(\arg w_k/2)$ and $\gamma_k=u_kd_k-iv_kd_{p_q(k)}^\dagger$.
Use $\arg0=0$ and argument $\pi$ on the negative real axis.
Take $h=J$ and $q=0$ in these definitions. For each site $j$, define coefficient pairs
$$
\alpha^-_{j,k}=\overline{\phi_{kj}}(u_k+iv_k),\quad
\alpha^+_{j,k}=\phi_{kj}(u_k-iv_k),
$$
$$
\beta^-_{j,k}=\overline{\phi_{kj}}(-u_k+iv_k),\quad
\beta^+_{j,k}=\phi_{kj}(u_k+iv_k).
$$
For pairs $a=(a^-,a^+)$ and $b=(b^-,b^+)$ put
$\Phi(a)=\sum_k(a^-_k\gamma_k+a^+_k\gamma_k^\dagger)$ and
$\chi(a,b)=\sum_k a^-_kb^+_k$.
Write $A_j=c_j^\dagger+c_j$, $B_j=c_j^\dagger-c_j$ and
$Q=\prod_k(I-\gamma_k^\dagger\gamma_k)$.
Here $Q$ has trace one. For $N\ge2$ and $J>0$, it is a ground density of the original
periodic spin Hamiltonian
$$
H=-J\left(\sum_{j=0}^{N-2}X_jX_{j+1}+X_{N-1}X_0\right)-J\sum_j Z_j.
$$
Both bonds of the two-site ring are retained. Set
$C^{AA}_{ij}=\chi(\alpha_i,\alpha_j)$, $C^{BB}_{ij}=\chi(\beta_i,\beta_j)$,
$K_{ij}=\chi(\alpha_i,\beta_j)$ and $L_{ij}=\chi(\beta_i,\alpha_j)$;
$\delta_{ij}$ is one when the cyclic sites coincide and zero otherwise.

Fix $J>0$ and define
$C_N^J(r)=\operatorname{Re}\operatorname{tr}(Z_0Z_{r\bmod N}Q)
-\operatorname{Re}\operatorname{tr}(Z_0Q)\operatorname{Re}\operatorname{tr}(Z_{r\bmod N}Q)$.
For every positive integer $r$, the thermodynamic limit
$L_J(r)=\lim_{n\to\infty}C_{n+2}^J(r)$ exists. Its subsequent large-distance limit is
$$
\lim_{r\to\infty,\ r\in\mathbb N}r^2L_J(r)=\frac{1}{\pi^2}.
$$
The size limit is taken before the distance limit.

Source: the finite original-spin identity and its evaluation are derived here. The observable
conventions are discussed in
[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners* (§8,
(229)–(235), p. 55)][mbeng2024quantumIsing]. -/
lemma critical_connected_covariance_scaled_limit (J : ℝ) (hJ : 0 < J) :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 2 *
      limUnder atTop (fun n : ℕ => criticalConnectedCovariance J (n + 2) r))
      atTop (𝓝 (1 / Real.pi ^ 2)) := by
  have hz : Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [div_pow] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).pow 2
  have hd : Tendsto (fun r : ℕ => (1 : ℝ) - (1 / (r : ℝ) ^ 2) / 4) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hz.div_const 4)
  have ht : Tendsto (fun r : ℕ => (1 / Real.pi ^ 2) /
      (1 - (1 / (r : ℝ) ^ 2) / 4)) atTop (𝓝 (1 / Real.pi ^ 2)) := by
    convert (tendsto_const_nhds (x := 1 / Real.pi ^ 2)).div hd (by norm_num) using 1
    simp
  have heq : (fun r : ℕ => (r : ℝ) ^ 2 *
      limUnder atTop (fun n : ℕ => criticalConnectedCovariance J (n + 2) r)) =ᶠ[atTop]
      (fun r : ℕ => (1 / Real.pi ^ 2) / (1 - (1 / (r : ℝ) ^ 2) / 4)) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hrpos : 0 < r := by omega
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hrnz : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hrpos
    have hd0 : 4 * (r : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hx : (1 : ℝ) - (1 / (r : ℝ) ^ 2) / 4 ≠ 0 := by
      intro h
      field_simp [hrnz] at h
      nlinarith
    rw [(critical_connected_covariance_tendsto J hJ r hrpos).limUnder_eq]
    field_simp [Real.pi_ne_zero, hrnz, hd0, hx]
  exact ht.congr' heq.symm

end PhyslibExt.CondensedMatter.QuantumIsingCorrelations
