# Rotation-symmetric bosonic codes and number-phase structure

An $N$-fold rotation-symmetric bosonic code ($N \ge 1$) is a qubit subspace of $L^2(\mathbb{R})$ on which $\hat{R}_N = e^{i(2\pi/N)\hat{n}}$ acts as $+I$ and $\hat{R}_{2N} = e^{i(\pi/N)\hat{n}}$ acts as logical $\bar{Z}$; photon-number shifts below $N$ are detectable, while $d_\theta = \pi / N$ is the smallest phase rotation acting as a nontrivial logical operator.

Let $\hat{n} = \hat{a}^\dagger \hat{a}$ be the bosonic number operator on $L^2(\mathbb{R})$ with Fock basis $\{|m\rangle\}_{m \ge 0}$, let $N \ge 1$ be an integer, and define the discrete phase-space rotation operator $\hat{R}_M = e^{i(2\pi / M)\hat{n}}$ for integer $M \ge 1$.

**(1) Symmetry definition and Fock-space support.** (Grimsmo–Combes–Baragiola 2020, Section II, equations (4) and (9)) A two-dimensional subspace $\mathcal{C} = \operatorname{span}\{|0_N\rangle, |1_N\rangle\} \subset L^2(\mathbb{R})$ is an *order-$N$ rotation-symmetric bosonic code* if $\hat{R}_N$ acts as $+I$ on $\mathcal{C}$ and $\hat{R}_{2N}$ acts as logical Pauli $\bar{Z}$:

$$
\hat{R}_N |\mu_N\rangle = |\mu_N\rangle, \qquad \hat{R}_{2N} |\mu_N\rangle = (-1)^\mu |\mu_N\rangle \qquad (\mu \in \{0, 1\}).
$$

Equivalently, there exist normalized Fock amplitudes $\{f_{k N}\}_{k \ge 0}$ ($\sum_{k=0}^\infty |f_{2k N}|^2 = \sum_{k=0}^\infty |f_{(2k+1)N}|^2 = 1$) such that the dual codewords $|\pm_N\rangle = \frac{1}{\sqrt{2}}(|0_N\rangle \pm |1_N\rangle)$ take the form (equation (9a))

$$
|+_N\rangle = \frac{1}{\sqrt{2}} \sum_{k=0}^{\infty} f_{k N}\, |k N\rangle, \qquad |-_N\rangle = \frac{1}{\sqrt{2}} \sum_{k=0}^{\infty} (-1)^k f_{k N}\, |k N\rangle
$$

(so $|0_N\rangle$ is supported on Fock numbers $2 k N$ and $|1_N\rangle$ on $(2k + 1) N$), unifying four-component cat codes ($N = 2$) and binomial codes ($N = S + 1$).

**(2) Number-shift detectability and rotational distance.** (Grimsmo–Combes–Baragiola 2020, equation (13)) Define the number distance $d_n = N$ and the rotational distance $d_\theta = \pi / N$. Because $|0_N\rangle$ and $|1_N\rangle$ have Fock supports separated by $N$ modulo $2N$, every photon-number shift of magnitude strictly below $N$ maps $\mathcal{C}$ outside $\mathcal{C}$ and is detectable via photon-number measurement modulo $N$. Dually, $d_\theta = \pi / N$ is the smallest rotation angle implementing the logical operator $\bar{Z} = \hat{R}_{2N}$ (while small rotations $\theta < \pi / N$ are not strictly detectable in general without additional code structure).

## Depends on

- [Knill–Laflamme photon-loss condition for four-component cat codes](cat-code-knill-laflamme-photon-loss-condition.md)
- [Binomial bosonic codes and exact photon-loss recovery](binomial-bosonic-codes-and-exact-photon-loss-recovery.md)

## Proof depends on

- [The Knill–Laflamme conditions](../knill-laflamme-conditions/is-correctable-iff-knill-laflamme.md)

## Sources

- A. L. Grimsmo, J. Combes and B. Q. Baragiola, *Quantum computing with rotation-symmetric bosonic codes*, Phys. Rev. X 10 (2020), 011058, Section II, equations (4), (9) and (13). <https://doi.org/10.1103/PhysRevX.10.011058>
