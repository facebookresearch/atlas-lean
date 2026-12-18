# Optimal Lieb–Oxford constant

Find the sharp universal lower bound on indirect Coulomb energy in terms of $\int \rho^{4/3}$. This is an exact constraint relevant to density-functional approximations.

## What would settle it

Define the Coulomb expectation, Hartree self-energy, admissible N-particle distributions, and density. Prove the optimal constant C in $E_{\mathrm{ind}} \ge -C \int \rho^{4/3}$, including matching sharpness. The proposed equality to the uniform-electron-gas constant requires that thermodynamic constant to be independently defined, not defined as the answer.

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Lewin, Lieb and Seiringer prove that the best constant is at most about 1.58 and record that it is at least 1.44; they cite the conjecture that the best constant equals the negative of the uniform-electron-gas energy constant.

This page records the cited research question and asserts no theorem or present-status certification.

## Depends on

- [One-particle charge measure](one-particle-charge-measure.md)
- [Indirect Coulomb energy at fixed density](indirect-coulomb-energy-of-density.md)

## Proof depends on

- [Lieb–Oxford inequality](density-functional-theory/lieb-oxford-inequality.md)

## Expansion

- State the Hartree self-energy as a standalone functional on finite nonnegative Borel measures: it is the half-weighted Coulomb integral written explicitly in the fixed-density indirect energy, with divergent integrals assigned $+\infty$.
- Determine the least constant $C$ such that $E_{\mathrm{ind}}[\rho(x)\,dx]\ge -C\int_{\mathbb R^3}\rho(x)^{4/3}\,dx$ for every nonnegative function $\rho\in L^1(\mathbb R^3)\cap L^{4/3}(\mathbb R^3)$ of positive integer mass. Prove the inequality at the proposed value and show that no smaller constant works.
- Define the uniform-electron-gas energy per unit volume at unit density independently of $C$, by specifying a finite-volume problem, its boundary convention and normalization, and justifying the thermodynamic limit. Then establish or refute the conjectured identity $C=-e_{\mathrm{UEG}}$, where $e_{\mathrm{UEG}}$ denotes that limit.

## Sources

- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Improved Lieb-Oxford bound on the indirect and exchange energies*, arXiv:2203.12473v3 (2022), §1. <https://arxiv.org/abs/2203.12473v3>
