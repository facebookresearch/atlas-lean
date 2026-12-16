/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingPhysicalParity
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Finset.Card

/-!
# Original spin parity and the finite canonical vacuum sign

## i. Overview

On the original N-qubit space, P=∏_j Z_j is exp(iπΣ_j c_j†c_j),
including N=0. For N≥1, q=0 when odd=false and q=1 when odd=true,
the phases are λ₀,k=exp((2k+1)πi/N) and λ₁,k=exp(2πik/N), using 0≤k<N.
The partners are κ₀(k)=−k−1 and κ₁(k)=−k in ZMod N. For real J,h,
the band vector is w_q,k=2(h−J Re λ_q,k)+2iJ Im λ_q,k.

At J=0,h=1 the canonical operators γ_k are Fourier annihilators, and
P E_q(σ)=(−1)^|σ|E_q(σ), where
E_q(σ)=∏_k(γ_k†γ_k if σ_k=true, otherwise I−γ_k†γ_k)
is the rank-one occupation projection and |σ| counts occupied labels.
Each distinct partner pair preserves its two-mode parity. A fixed label
reverses parity exactly when Re w_q,k<0. The prescribed chart uses arg(0)=0
and arg(w)=π on the negative real axis; zero energy is not counted as negative.

Thus δ_q=(−1)^m_q, with m_q=card{k:κ_q(k)=k and Re w_q,k<0},
and P=δ_q∏_k(I−2γ_k†γ_k). Consequently
P E_q(σ)=δ_q(−1)^|σ|E_q(σ), and the empty canonical projection has
spin parity δ_q. These finite matrix identities include odd lengths,
arbitrary real J,h and zero band energies on the original N-qubit space.

## ii. Key results

* `exp_totalOccupation`: P=exp(iπΣ_j c_j†c_j), including the empty chain.
* `modeParity_pair_free`: each distinct partner pair preserves its parity.
* `modeParity_fixed`: a negative fixed mode reverses its Fourier parity.
* `parity_eq_vacuumSign_modeParityProduct`: P=δ_q∏_k(I−2γ_k†γ_k).
* `parity_occupationProjector`: P E_q(σ)=δ_q(−1)^|σ|E_q(σ).

## iii. Structure

* A. Computational-basis number and parity matrices.
* B. Fourier occupation states on the original spin space.
* C. Paired and fixed canonical occupations and their parity.
* D. The full canonical vacuum sign.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10; (55)–(64), p. 15;
(287), p. 67)][mbeng2024quantumIsing].
The prescribed chart, original-spin finite matrix proofs, odd lengths,
arbitrary real parameters and zero-energy extension are derived here.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Operator

namespace PhyslibExt.CondensedMatter.QuantumIsingVacuumParity

open QuantumIsingJordanWigner QuantumIsingFourier QuantumIsingBogoliubov QuantumIsingOccupations
open MathlibExt.Quantum.PauliXZ

variable {N : ℕ}

/-! ## A. Computational-basis number and parity matrices -/

/- On N qubits, c_j†c_j is diagonal with the computational occupation bit x_j ∈ {0,1}.
The basis is x : Fin N → ZMod 2, and the bit is read as its natural representative. -/
private lemma occupation_diagonal (j : Fin N) :
    occupation j = Matrix.diagonal (fun x : Basis N => ((x j).val : ℂ)) := by
  classical
  ext y x
  rw [occupation_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply,
    spinZ_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst y
    simp only [ite_true]
    have hb : x j = 0 ∨ x j = 1 :=
      (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x j)
    rcases hb with hb | hb <;> rw [hb] <;>
      norm_num [show (1 : ZMod 2).val = 1 by decide]
  · simp [h]

/- On N qubits, the total site occupation T = ∑_j c_j†c_j is diagonal with eigenvalue
∑_j x_j on the computational state x : Fin N → ZMod 2. The empty chain is included. -/
private lemma totalOccupation_diagonal :
    (∑ j : Fin N, occupation j) =
      Matrix.diagonal (fun x : Basis N => ((∑ j : Fin N, (x j).val : ℕ) : ℂ)) := by
  classical
  ext y x
  by_cases h : y = x
  · subst y
    simp only [Matrix.sum_apply, occupation_diagonal, Matrix.diagonal_apply_eq, Nat.cast_sum]
  · simp [Matrix.sum_apply, occupation_diagonal, h]

/- On N qubits, original spin parity P = ∏_j Z_j is diagonal with eigenvalue
(−1)^(∑_j x_j) on the computational state x : Fin N → ZMod 2.
The empty chain has parity +1. -/
private lemma parity_diagonal :
    parity N = Matrix.diagonal
      (fun x : Basis N => (-1 : ℂ) ^ (∑ j : Fin N, (x j).val)) := by
  classical
  ext y x
  rw [parity, pauliXZ_apply]
  simp only [add_zero, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst y
    simp only [ite_true]
    have hd : (fun _ : Fin N => (1 : ZMod 2)) ⬝ᵥ x =
        ((∑ j : Fin N, (x j).val : ℕ) : ZMod 2) := by
      simp [dotProduct, Nat.cast_sum]
    rw [hd, ZMod.val_natCast]
    apply neg_one_pow_congr
    simp [Nat.even_iff]
  · simp [h]

/-- On $\mathcal H_N=(\mathbb C^2)^{\otimes N}$, use the computational basis
$|x\rangle$ for $x\in\{0,1\}^N$, and let $I$ be the identity.
The Pauli operators satisfy $X_j|x\rangle=|x+e_j\rangle$ and
$Z_j|x\rangle=(-1)^{x_j}|x\rangle$, where addition of bits is modulo two.
Let $Y_j=iX_jZ_j$, $a_j=(\prod_{r<j}Z_r)X_j$,
$b_j=(\prod_{r<j}Z_r)Y_j$, $c_j=(a_j+ib_j)/2$ and $P=\prod_jZ_j$.
Sites have labels $0\le j<N$, and all operators are $2^N\times2^N$ complex matrices. The symbol
$\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise.

Let $N\ge0$, including the empty chain.

For every $N\ge0$, $\exp(i\pi\sum_jc_j^\dagger c_j)=P$, with the matrix exponential and the
empty chain included.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§1, (16), p. 8; §2, (27)–(28), p. 10; (287), p. 67)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem exp_totalOccupation :
    NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • (∑ j : Fin N, occupation j)) =
      parity N := by
  classical
  rw [totalOccupation_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal, parity_diagonal]
  apply congrArg Matrix.diagonal
  funext x
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  change Complex.exp (((Real.pi : ℂ) * Complex.I) *
    ((∑ j : Fin N, (x j).val : ℕ) : ℂ)) = _
  rw [mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-! ## B. Fourier occupation states on the original spin space -/

variable [NeZero N]

/- For N ≥ 1, in either spin-parity momentum sector q, the reference Bogoliubov
annihilator γ_k at J = 0, h = 1 equals c̃_k, the Fourier annihilator on the original
N-qubit computational space. Its band vector is the positive real number 2. -/
private lemma bogoliubovAnnihilation_free (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation 0 1 odd k =
      fourierAnnihilation (boundaryTwist N odd) k := by
  have hw : bandVector 0 1 odd k = 2 := by simp [bandVector]
  have hu : mixingCos 0 1 odd k = 1 := by simp [mixingCos, hw]
  have hv : mixingSin 0 1 odd k = 0 := by simp [mixingSin, hw]
  simp [bogoliubovAnnihilation, hu, hv]

/- For N ≥ 1, in either momentum sector q, the reference canonical number matrix
at J = 0, h = 1 is exactly c̃_k†c̃_k on the original N-qubit computational space. -/
private lemma number_free (odd : Bool) (k : ZMod N) :
    number 0 1 odd k = fourierCreation (boundaryTwist N odd) k *
      fourierAnnihilation (boundaryTwist N odd) k := by
  rw [number, bogoliubovAnnihilation_free]
  rfl

/- For N ≥ 1 and either momentum sector q, the total site occupation ∑_j c_j†c_j
equals ∑_k γ_k†γ_k at J = 0, h = 1, on the original N-qubit computational space.
These γ_k are the Fourier annihilators in the chosen sector. -/
private lemma totalOccupation_free (odd : Bool) :
    (∑ j : Fin N, occupation j) = ∑ k : ZMod N, number 0 1 odd k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hs : (∑ j : ZMod (n + 1), siteCreation j * siteAnnihilation j) =
      ∑ j : Fin (n + 1), occupation j := rfl
  simp only [number_free]
  rw [total_occupation_fourier, hs]

/- For N ≥ 1, momentum sector q and σ : ZMod N → Bool, let
E_q(σ) = ∏_k (c̃_k†c̃_k if σ_k=true, otherwise I−c̃_k†c̃_k) on the original
N-qubit computational space. Then (∑_j c_j†c_j) E_q(σ) = |σ| E_q(σ), where
|σ| = ∑_k (1 if σ_k=true, otherwise 0). The reference projections
at J = 0, h = 1 are exactly these Fourier occupation projections. -/
private lemma totalOccupation_occupationProjector_free (odd : Bool) (config : ZMod N → Bool) :
    (∑ j : Fin N, occupation j) * occupationProjector 0 1 odd Finset.univ config =
      ((∑ k : ZMod N, if config k then 1 else 0 : ℕ) : ℂ) •
        occupationProjector 0 1 odd Finset.univ config := by
  let E := occupationProjector 0 1 odd Finset.univ config
  change (∑ j : Fin N, occupation j) * E = _ • E
  have hn (k : ZMod N) : number 0 1 odd k * E = if config k then E else 0 :=
    number_occupationProjector 0 1 odd Finset.univ k (Finset.mem_univ k) config
  calc
    _ = ∑ k : ZMod N, if config k then E else 0 := by
      rw [totalOccupation_free odd, Finset.sum_mul]
      simp only [hn]
    _ = (∑ k : ZMod N, ((if config k then 1 else 0 : ℕ) : ℂ)) • E := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro k _
      cases config k <;> simp
    _ = _ := by simp only [Nat.cast_sum]

set_option backward.isDefEq.respectTransparency false in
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

At $J=0,h=1$, for every configuration $\sigma$, $PE_q(\sigma)=(-1)^{|\sigma|}E_q(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
(§2, (27)–(28), p. 10; §3, (38)–(41), pp. 12–13; (287), p. 67)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem parity_occupationProjector_free (odd : Bool) (config : ZMod N → Bool) :
    parity N * occupationProjector 0 1 odd Finset.univ config =
      (-1 : ℂ) ^ (∑ k : ZMod N, if config k then 1 else 0 : ℕ) •
        occupationProjector 0 1 odd Finset.univ config := by
  let E := occupationProjector 0 1 odd Finset.univ config
  let m : ℕ := ∑ k : ZMod N, if config k then 1 else 0
  let s : ℂ := ((Real.pi : ℂ) * Complex.I) * (m : ℂ)
  have hs : SemiconjBy E (s • (1 : Operator N))
      (((Real.pi : ℂ) * Complex.I) • (∑ j : Fin N, occupation j)) := by
    dsimp only [SemiconjBy, E, s, m]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one,
      totalOccupation_occupationProjector_free, smul_smul]
  have he := hs.exp_right
  have hc : NormedSpace.exp (s • (1 : Operator N)) = (-1 : ℂ) ^ m • (1 : Operator N) := by
    calc
      _ = Complex.exp s • (1 : Operator N) := by
        simpa only [Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ] using
          (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Operator N) s).symm
      _ = _ := by
        rw [show s = (m : ℂ) * ((Real.pi : ℂ) * Complex.I) by dsimp [s]; ring,
          Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  change parity N * E = (-1 : ℂ) ^ m • E
  rw [← exp_totalOccupation, ← he.eq, hc, Matrix.mul_smul, mul_one]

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

At $J=0,h=1$, the empty Fourier occupation projection satisfies $PE_q(0)=E_q(0)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §1, (16), p. 8; §2, (27)–(28), p. 10; (55)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma parity_fourierVacuum (odd : Bool) :
    parity N * occupationProjector 0 1 odd Finset.univ (fun _ => false) =
      occupationProjector 0 1 odd Finset.univ (fun _ => false) := by
  simpa using parity_occupationProjector_free (N := N) odd (fun _ => false)

/-! ## C. Paired canonical occupations and their parity -/

/- For N ≥ 1, real J,h and either momentum sector, the difference of canonical
occupations at k and p(k) equals the difference of Fourier occupations on the original
spin space. This includes fixed partner labels, zero energy and the negative-axis chart.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (55)–(64), p. 15)][mbeng2024quantumIsing].
The source supplies the paired canonical operators for even lengths and its nonsingular
chart. The matrix occupation-difference identity, every positive length, arbitrary real
J,h and all charts are derived here. -/
private lemma number_sub_partner (J h : ℝ) (odd : Bool) (k : ZMod N) :
    number J h odd k - number J h odd (partner odd k) =
      fourierCreation (boundaryTwist N odd) k *
        fourierAnnihilation (boundaryTwist N odd) k -
      fourierCreation (boundaryTwist N odd) (partner odd k) *
        fourierAnnihilation (boundaryTwist N odd) (partner odd k) := by
  let u : ℂ := mixingCos J h odd k
  let v : ℂ := mixingSin J h odd k
  let q := boundaryTwist N odd
  let p := partner odd k
  have hn : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    exact_mod_cast mixing_normalization J h odd k
  have hkk : fourierAnnihilation q k * fourierCreation q k =
      (1 : Operator N) - fourierCreation q k * fourierAnnihilation q k := by
    apply eq_sub_of_add_eq
    simpa only [ite_true] using fourier_annihilation_creation_car q k k
  have hpp : fourierAnnihilation q p * fourierCreation q p =
      (1 : Operator N) - fourierCreation q p * fourierAnnihilation q p := by
    apply eq_sub_of_add_eq
    simpa only [ite_true] using fourier_annihilation_creation_car q p p
  have hcc : fourierCreation q p * fourierCreation q k =
      -(fourierCreation q k * fourierCreation q p) :=
    eq_neg_of_add_eq_zero_left (fourier_creation_car q p k)
  have haa : fourierAnnihilation q k * fourierAnnihilation q p =
      -(fourierAnnihilation q p * fourierAnnihilation q k) :=
    eq_neg_of_add_eq_zero_left (fourier_annihilation_car q k p)
  have hv : (Complex.I * v) * (Complex.I * v) = -(v ^ 2) := by
    calc
      _ = (Complex.I * Complex.I) * (v * v) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [number, number, ← bogoliubov_partner_occupation J h odd k,
    bogoliubov_adjoint, bogoliubov_partner_adjoint,
    bogoliubovAnnihilation, bogoliubovPartner]
  simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  change _ = fourierCreation q k * fourierAnnihilation q k -
    fourierCreation q p * fourierAnnihilation q p
  calc
    _ = (u ^ 2 + v ^ 2) •
        (fourierCreation q k * fourierAnnihilation q k -
          fourierCreation q p * fourierAnnihilation q p) := by
      dsimp only [u, v, q, p] at hv hkk hpp hcc haa ⊢
      simp only [hv, hkk, hpp, hcc, haa]
      module
    _ = _ := by rw [hn, one_smul]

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

For every cyclic $k$, define the mode parity $M_{q,k}=I-2n_k$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §1, (16), p. 8; §2, (27)–(28), p. 10; (55)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def modeParity (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  1 - (2 : ℂ) • number J h odd k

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

For all cyclic labels $k,l$, $M_{q,k}M_{q,l}=M_{q,l}M_{q,k}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §1, (16), p. 8; §2, (27)–(28), p. 10; (55)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma modeParity_commute (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    Commute (modeParity J h odd k) (modeParity J h odd l) := by
  change (1 - (2 : ℂ) • number J h odd k) * (1 - (2 : ℂ) • number J h odd l) =
    (1 - (2 : ℂ) • number J h odd l) * (1 - (2 : ℂ) • number J h odd k)
  simp only [mul_sub, sub_mul, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [(number_commute J h odd k l).eq]
  module

/- For N≥1, real J,h and k,l in ZMod N, put n_k=γ_k†γ_k.
Then (I−2n_k)(I−2n_l)=I−2(n_k−n_l)² on the N-qubit space.
The canonical number matrices are commuting projections; k=l is included. -/
private lemma modeParity_pair (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    modeParity J h odd k * modeParity J h odd l =
      1 - (2 : ℂ) • (number J h odd k - number J h odd l) ^ 2 := by
  simp only [modeParity, pow_two, mul_sub, sub_mul, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, number_idempotent,
    (number_commute J h odd k l).eq]
  module

/- For N≥1, real J,h and k in ZMod N, (I−2γ_k†γ_k)²=I
on the original N-qubit space. -/
private lemma modeParity_involution (J h : ℝ) (odd : Bool) (k : ZMod N) :
    modeParity J h odd k * modeParity J h odd k = 1 := by
  rw [modeParity_pair]
  simp

/- For N ≥ 1, real J,h and either sector, the two-mode parity at k,p(k) equals
the Fourier two-mode parity on the original spin space. Both particle-hole flips
in a negative-axis pair leave this product unchanged.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (55)–(64), p. 15; (287), p. 67)][mbeng2024quantumIsing].
The source supplies the paired canonical operators for even lengths and its nonsingular
chart. This matrix pair-parity identity for every positive length, arbitrary real J,h,
zero energy and the negative-axis chart is derived here. -/
private lemma modeParity_pair_free (J h : ℝ) (odd : Bool) (k : ZMod N) :
    modeParity J h odd k * modeParity J h odd (partner odd k) =
      modeParity 0 1 odd k * modeParity 0 1 odd (partner odd k) := by
  rw [modeParity_pair, modeParity_pair, number_sub_partner, number_free, number_free]

/- On a joint canonical occupation projection, each mode parity reads its occupation bit:
it acts by −1 on an occupied mode and +1 on an empty mode. -/
private lemma modeParity_occupationProjector (J h : ℝ) (odd : Bool) (k : ZMod N)
    (config : ZMod N → Bool) :
    modeParity J h odd k * occupationProjector J h odd Finset.univ config =
      (-1 : ℂ) ^ (if config k then 1 else 0 : ℕ) •
        occupationProjector J h odd Finset.univ config := by
  simp only [modeParity, sub_mul, one_mul, Matrix.smul_mul,
    number_occupationProjector J h odd Finset.univ k (Finset.mem_univ k) config]
  cases config k <;> simp
  module

/- The band vector is real at a fixed partner label, for arbitrary real J,h. -/
private lemma bandVector_fixed_im (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) : (bandVector J h odd k).im = 0 := by
  have hw := bandVector_partner J h odd k
  rw [hk] at hw
  have hi := congrArg Complex.im hw
  simp only [Complex.conj_im] at hi
  linarith

/- At a fixed partner label with nonnegative real band vector, the canonical annihilator
is the Fourier annihilator. The zero-energy case uses arg(0)=0 and is included. -/
private lemma bogoliubovAnnihilation_fixed_nonneg (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) (hw : 0 ≤ (bandVector J h odd k).re) :
    bogoliubovAnnihilation J h odd k =
      fourierAnnihilation (boundaryTwist N odd) k := by
  have ha : (bandVector J h odd k).arg = 0 :=
    Complex.arg_eq_zero_iff.mpr ⟨hw, bandVector_fixed_im J h odd k hk⟩
  simp [bogoliubovAnnihilation, mixingCos, mixingSin, ha]

/- At a fixed partner label with negative real band vector, the canonical annihilator
is −i times the Fourier creator, in the prescribed arg=π chart. -/
private lemma bogoliubovAnnihilation_fixed_neg (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) (hw : (bandVector J h odd k).re < 0) :
    bogoliubovAnnihilation J h odd k =
      (-Complex.I) • fourierCreation (boundaryTwist N odd) k := by
  have ha : (bandVector J h odd k).arg = Real.pi :=
    Complex.arg_eq_pi_iff.mpr ⟨hw, bandVector_fixed_im J h odd k hk⟩
  simp [bogoliubovAnnihilation, mixingCos, mixingSin, ha, hk,
    Real.cos_pi_div_two, Real.sin_pi_div_two]

/- For N≥1, real J,h and a partner-fixed label k with Re w_q,k≥0,
γ_k†γ_k equals the Fourier number matrix at J=0,h=1.
Zero energy is included in the prescribed arg(0)=0 chart. -/
private lemma number_fixed_nonneg (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) (hw : 0 ≤ (bandVector J h odd k).re) :
    number J h odd k = number 0 1 odd k := by
  rw [number, bogoliubovAnnihilation_fixed_nonneg J h odd k hk hw, number_free]
  rfl

/- For N≥1, real J,h and a partner-fixed label k with Re w_q,k<0,
γ_k†γ_k equals I minus the Fourier number matrix at J=0,h=1.
This uses the prescribed negative-real-axis chart arg(w_q,k)=π. -/
private lemma number_fixed_neg (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) (hw : (bandVector J h odd k).re < 0) :
    number J h odd k = 1 - number 0 1 odd k := by
  calc
    _ = fourierAnnihilation (boundaryTwist N odd) k *
        fourierCreation (boundaryTwist N odd) k := by
      rw [number, bogoliubovAnnihilation_fixed_neg J h odd k hk hw]
      simp [Matrix.conjTranspose_smul, smul_smul, fourierCreation, Complex.I_mul_I]
    _ = _ := by
      rw [number_free]
      apply eq_sub_of_add_eq
      simpa only [ite_true] using
        fourier_annihilation_creation_car (boundaryTwist N odd) k k

/- For N ≥ 1, real J,h and a fixed partner label, the canonical mode parity equals
the Fourier mode parity, with a minus sign precisely when the real band vector is negative.
This sign is determined on the original spin space, independently of a physical-sector choice.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (55)–(64), p. 15; (287), p. 67)][mbeng2024quantumIsing].
The fixed-mode sign in this prescribed chart, including zero energy, odd lengths and
arbitrary real J,h, is derived here from the actual Fourier and canonical matrices. -/
private lemma modeParity_fixed (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) :
    modeParity J h odd k =
      if (bandVector J h odd k).re < 0 then -modeParity 0 1 odd k
      else modeParity 0 1 odd k := by
  by_cases hw : (bandVector J h odd k).re < 0
  · rw [ite_eq_left hw]
    dsimp only [modeParity]
    rw [number_fixed_neg J h odd k hk hw]
    simp only [smul_sub]
    module
  · rw [ite_eq_right hw]
    dsimp only [modeParity]
    rw [number_fixed_nonneg J h odd k hk (le_of_not_gt hw)]

/-! ## D. The finite canonical parity product and vacuum sign -/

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

For every subset $s$, define the commuting product $M_{q,s}$, with empty product $I$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §1, (16), p. 8; §2, (27)–(28), p. 10; (55)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def modeParityProduct (J h : ℝ) (odd : Bool)
    (s : Finset (ZMod N)) : Operator N :=
  s.noncommProd (modeParity J h odd)
    (fun k _ l _ _ => modeParity_commute J h odd k l)

@[simp]
lemma modeParityProduct_empty (J h : ℝ) (odd : Bool) :
    modeParityProduct J h odd (∅ : Finset (ZMod N)) = 1 := by rfl

/- Inserting a new label multiplies the finite mode-parity product by its factor. -/
private lemma modeParityProduct_insert (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (k : ZMod N) (hk : k ∉ s) :
    modeParityProduct J h odd (insert k s) =
      modeParity J h odd k * modeParityProduct J h odd s := by
  exact Finset.noncommProd_insert_of_notMem _ _ _ _ hk

/- Removing a present label extracts its mode-parity factor on the left. -/
private lemma modeParityProduct_erase (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (k : ZMod N) (hk : k ∈ s) :
    modeParity J h odd k * modeParityProduct J h odd (s.erase k) =
      modeParityProduct J h odd s := by
  exact Finset.mul_noncommProd_erase s hk (modeParity J h odd) _

/- On a full joint occupation projection E_q(σ), the product over s acts by
(−1)^(∑_{k∈s} σ_k), where the Boolean occupation bit is read as 0 or 1. -/
private lemma modeParityProduct_occupationProjector (J h : ℝ) (odd : Bool)
    (s : Finset (ZMod N)) (config : ZMod N → Bool) :
    modeParityProduct J h odd s * occupationProjector J h odd Finset.univ config =
      (-1 : ℂ) ^ (∑ k ∈ s, if config k then 1 else 0 : ℕ) •
        occupationProjector J h odd Finset.univ config := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [modeParityProduct_insert J h odd s k hk, mul_assoc, ih,
      Matrix.mul_smul, modeParity_occupationProjector, smul_smul,
      Finset.sum_insert hk, pow_add, mul_comm]

/- For N ≥ 1 and either sector, the product of all Fourier number parities
equals original spin parity P = ∏_j Z_j. Derived here using the full reference
occupation resolution on the original spin space. -/
private lemma modeParityProduct_free (odd : Bool) :
    modeParityProduct 0 1 odd (Finset.univ : Finset (ZMod N)) = parity N := by
  classical
  let A := modeParityProduct 0 1 odd (Finset.univ : Finset (ZMod N))
  calc
    A = A * (∑ config : ZMod N → Bool,
        occupationProjector 0 1 odd Finset.univ config) := by
      rw [occupationProjector_sum, mul_one]
    _ = ∑ config : ZMod N → Bool,
        parity N * occupationProjector 0 1 odd Finset.univ config := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro config _
      exact (modeParityProduct_occupationProjector 0 1 odd Finset.univ config).trans
        (parity_occupationProjector_free odd config).symm
    _ = parity N * (∑ config : ZMod N → Bool,
        occupationProjector 0 1 odd Finset.univ config) := (Finset.mul_sum _ _ _).symm
    _ = parity N := by rw [occupationProjector_sum, mul_one]

/-! ## D. The full canonical vacuum sign -/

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

For every cyclic $k$, define the scalar fixed-mode sign $s_{q,k}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §1, (16), p. 8; §2, (27)–(28), p. 10; (55)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def fixedModeSign (J h : ℝ) (odd : Bool) (k : ZMod N) : ℂ := by
  classical
  exact if partner odd k = k ∧ (bandVector J h odd k).re < 0 then -1 else 1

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

If $p_q(k)\ne k$, then $s_{q,k}=1$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §1, (16), p. 8; §2, (27)–(28), p. 10; (55)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma fixedModeSign_nonfixed (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k ≠ k) : fixedModeSign J h odd k = 1 := by
  classical
  simp [fixedModeSign, hk]

/- At a fixed partner label, the canonical parity factor is its scalar
fixed-mode correction times the Fourier parity factor. -/
private lemma modeParity_fixed_sign (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) :
    modeParity J h odd k = fixedModeSign J h odd k • modeParity 0 1 odd k := by
  classical
  rw [modeParity_fixed J h odd k hk]
  by_cases hw : (bandVector J h odd k).re < 0 <;> simp [fixedModeSign, hk, hw]

/- For a finite set s stable under the partner involution, the canonical
mode-parity product equals the Fourier product times ∏_{k∈s} fixedModeSign(k).
Each distinct pair contributes no sign; each negative fixed mode contributes −1.
This finite original-spin matrix identity is derived here for every positive length. -/
private lemma modeParityProduct_partner_stable (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (hs : ∀ k ∈ s, partner odd k ∈ s) :
    modeParityProduct J h odd s =
      (∏ k ∈ s, fixedModeSign J h odd k) • modeParityProduct 0 1 odd s := by
  classical
  revert hs
  refine Finset.strongInductionOn s ?_
  intro s ih hs
  by_cases he : s = ∅
  · subst s
    simp
  obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr he
  by_cases hfixed : partner odd k = k
  · have hstable : ∀ j ∈ s.erase k, partner odd j ∈ s.erase k := by
      intro j hj
      obtain ⟨hjk, hjs⟩ := Finset.mem_erase.mp hj
      refine Finset.mem_erase.mpr ⟨?_, hs j hjs⟩
      intro hp
      have hj : j = partner odd k := by
        simpa only [partner_partner] using congrArg (partner odd) hp
      exact hjk (hj.trans hfixed)
    rw [← modeParityProduct_erase J h odd s k hk,
      ← modeParityProduct_erase 0 1 odd s k hk,
      ← Finset.mul_prod_erase s (fixedModeSign J h odd) hk,
      modeParity_fixed_sign J h odd k hfixed,
      ih (s.erase k) (Finset.erase_ssubset hk) hstable,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · have hl : partner odd k ∈ s.erase k :=
      Finset.mem_erase.mpr ⟨hfixed, hs k hk⟩
    let r := (s.erase k).erase (partner odd k)
    have hr : r ⊂ s :=
      lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hk)
    have hstable : ∀ j ∈ r, partner odd j ∈ r := by
      intro j hj
      obtain ⟨hjl, hjr⟩ := Finset.mem_erase.mp hj
      obtain ⟨hjk, hjs⟩ := Finset.mem_erase.mp hjr
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hs j hjs⟩⟩
      · intro hp
        have hj : j = k := by
          simpa only [partner_partner] using congrArg (partner odd) hp
        exact hjk hj
      · intro hp
        have hj : j = partner odd k := by
          simpa only [partner_partner] using congrArg (partner odd) hp
        exact hjl hj
    have hΓ : modeParityProduct J h odd s =
        modeParity J h odd k * (modeParity J h odd (partner odd k) *
          modeParityProduct J h odd r) := by
      rw [← modeParityProduct_erase J h odd s k hk,
        ← modeParityProduct_erase J h odd (s.erase k) (partner odd k) hl]
    have hF : modeParityProduct 0 1 odd s =
        modeParity 0 1 odd k * (modeParity 0 1 odd (partner odd k) *
          modeParityProduct 0 1 odd r) := by
      rw [← modeParityProduct_erase 0 1 odd s k hk,
        ← modeParityProduct_erase 0 1 odd (s.erase k) (partner odd k) hl]
    have hlnot : partner odd (partner odd k) ≠ partner odd k := by
      simpa only [partner_partner] using Ne.symm hfixed
    have hsign : (∏ j ∈ s, fixedModeSign J h odd j) =
        ∏ j ∈ r, fixedModeSign J h odd j := by
      rw [← Finset.mul_prod_erase s (fixedModeSign J h odd) hk,
        ← Finset.mul_prod_erase (s.erase k) (fixedModeSign J h odd) hl,
        fixedModeSign_nonfixed J h odd k hfixed,
        fixedModeSign_nonfixed J h odd (partner odd k) hlnot, one_mul, one_mul]
    rw [hΓ, hF, hsign, ih r hr hstable]
    simp only [← mul_assoc, Matrix.mul_smul, modeParity_pair_free]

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

Define the number of negative partner-fixed modes $m_q$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §1, (16), p. 8; §2, (27)–(28), p. 10; (55)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def negativeFixedCount (J h : ℝ) (odd : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : ZMod N =>
    partner odd k = k ∧ (bandVector J h odd k).re < 0).card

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

Define the canonical-vacuum sign $\delta_q=\prod_ks_{q,k}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §1, (16), p. 8; §2, (27)–(28), p. 10; (55)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
noncomputable def vacuumSign (J h : ℝ) (odd : Bool) : ℂ :=
  ∏ k : ZMod N, fixedModeSign J h odd k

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

For either sector $q$, $\delta_q=(-1)^{m_q}$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §1, (16), p. 8; §2, (27)–(28), p. 10; (55)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma vacuumSign_eq_neg_one_pow (J h : ℝ) (odd : Bool) :
    vacuumSign (N := N) J h odd = (-1 : ℂ) ^ negativeFixedCount (N := N) J h odd := by
  classical
  dsimp [vacuumSign, fixedModeSign, negativeFixedCount]
  rw [← Finset.prod_filter, Finset.prod_const]

/- For N≥1, real J,h and either sector, δ_q²=1 in ℂ, where
δ_q=(−1)^m_q and m_q counts partner-fixed labels with negative real band vector. -/
private lemma vacuumSign_mul_self (J h : ℝ) (odd : Bool) :
    vacuumSign (N := N) J h odd * vacuumSign (N := N) J h odd = 1 := by
  rw [vacuumSign_eq_neg_one_pow, ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/- The all-mode canonical parity product equals δ_q P on the original N-qubit
spin space, where δ_q=(−1)^m_q counts only negative fixed partner modes. -/
private lemma modeParityProduct_univ (J h : ℝ) (odd : Bool) :
    modeParityProduct J h odd (Finset.univ : Finset (ZMod N)) =
      vacuumSign (N := N) J h odd • parity N := by
  rw [modeParityProduct_partner_stable J h odd Finset.univ (by simp),
    modeParityProduct_free]
  rfl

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

For either sector $q$, $P=\delta_q\prod_k(I-2n_k)$ on the original spin space.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*, arXiv:2009.09208v2 (2024)
((55)–(64), p. 15; (287), p. 67)][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
theorem parity_eq_vacuumSign_modeParityProduct (J h : ℝ) (odd : Bool) :
    parity N = vacuumSign (N := N) J h odd •
      modeParityProduct J h odd (Finset.univ : Finset (ZMod N)) := by
  rw [modeParityProduct_univ, smul_smul, vacuumSign_mul_self, one_smul]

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

For either sector $q$ and every configuration $\sigma$,
$PE_q(\sigma)=\delta_q(-1)^{|\sigma|}E_q(\sigma)$.

Source: derived here. Conventions: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum
Ising chain for beginners*,
 arXiv:2009.09208v2 (2024), §1, (16), p. 8; §2, (27)–(28), p. 10; (55)–(64), p. 15; (287), p.
67][mbeng2024quantumIsing].
The finite matrix formulation and the displayed result are derived here. The odd-length
extension is derived here. Signed couplings and the zero/negative-real-axis chart are treated
here. -/
lemma parity_occupationProjector (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    parity N * occupationProjector J h odd Finset.univ config =
      (vacuumSign (N := N) J h odd *
        (-1 : ℂ) ^ (∑ k : ZMod N, if config k then 1 else 0 : ℕ)) •
        occupationProjector J h odd Finset.univ config := by
  rw [parity_eq_vacuumSign_modeParityProduct J h odd, Matrix.smul_mul,
    modeParityProduct_occupationProjector, smul_smul]

/- For N≥1, real J,h and either sector, let E_q(0)=∏_k(I−γ_k†γ_k)
be the rank-one empty canonical occupation projection on the N-qubit space.
Then P E_q(0)=δ_q E_q(0), with P=∏_j Z_j and δ_q=(−1)^m_q.
The count m_q includes only partner-fixed labels with negative real band vector;
zero energy is not counted. This finite original-spin identity is derived here. -/
private lemma parity_canonicalVacuum (J h : ℝ) (odd : Bool) :
    parity N * occupationProjector J h odd Finset.univ (fun _ => false) =
      vacuumSign (N := N) J h odd •
        occupationProjector J h odd Finset.univ (fun _ => false) := by
  simpa using parity_occupationProjector (N := N) J h odd (fun _ => false)

end PhyslibExt.CondensedMatter.QuantumIsingVacuumParity
