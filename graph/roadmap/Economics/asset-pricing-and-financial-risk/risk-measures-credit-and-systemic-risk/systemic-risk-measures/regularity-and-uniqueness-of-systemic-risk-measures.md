# Regularity and uniqueness of systemic risk measures

Let $\rho_B$ be the [systemic risk measure with scenario-dependent allocations](systemic-risk-measures-with-scenario-dependent-allocations.md) on $M^\Phi$, under the standing assumptions in its definition, assume $N\ge1$, and let $\mathcal{C}=\mathcal{C}_0\cap M^\Phi$ be its admissible allocations. Equip $M^\Phi$ with the finite product of the Luxemburg norm topologies on the component Orlicz hearts, and order its elements componentwise almost surely.

The map $\rho_B$ takes a real value at every $X\in M^\Phi$. It is convex and monotone decreasing, and is continuous and subdifferentiable in this topology throughout $M^\Phi=\operatorname{dom}(\rho_B)$. For every $X\in M^\Phi$,

$$
\rho_B(X)=\inf\left\{\sum_{n=1}^N Y_n:\ Y\in\mathcal{C},\ E\left[\sum_{n=1}^N u_n(X_n+Y_n)\right]=B\right\}.
$$

If an allocation $Y_X\in\mathcal{C}_0\cap M^\Phi$ attains the infimum defining $\rho_B(X)$, it is the unique optimal allocation.

## Depends on

- [Systemic risk measures with scenario-dependent allocations](systemic-risk-measures-with-scenario-dependent-allocations.md)

## Proof depends on

- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Biagini–Frittelli extension of the Namioka–Klee theorem](biagini-frittelli-extension-of-the-namioka-klee-theorem.md)

## Expansion

- Prove that the Orlicz heart $M^\Phi$ is a Banach space (used without proof in Biagini, Fouque, Frittelli and Meyer-Brandis, 2020, Appendix A.1, proof of Proposition 2.4).

## Sources

- F. Biagini, J.-P. Fouque, M. Frittelli and T. Meyer-Brandis, “On fairness of systemic risk measures”, *Finance and Stochastics* 24(2) (2020), 513–564, <https://doi.org/10.1007/s00780-020-00417-4>; open-access version of record: <https://link.springer.com/content/pdf/10.1007/s00780-020-00417-4.pdf>: Section 2.2, (2.3), Assumption 2.2 and Proposition 2.4(a,b); Appendix A.1.
