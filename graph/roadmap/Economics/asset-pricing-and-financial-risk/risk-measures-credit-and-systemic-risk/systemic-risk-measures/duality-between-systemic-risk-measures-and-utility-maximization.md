# Duality between systemic risk measures and utility maximization

Let $\rho_B$ be the [systemic risk measure with scenario-dependent allocations](systemic-risk-measures-with-scenario-dependent-allocations.md) on $M^\Phi$, under the standing assumptions in its definition, with admissible allocations $\mathcal{C}=\mathcal{C}_0\cap M^\Phi$. Assume $N\ge1$. For $X\in M^\Phi$ and $A\in\mathbb{R}$, put

$$
\pi_A(X)=\sup\left\{E\left[\sum_{n=1}^N u_n(X_n+Y_n)\right]:\ Y\in\mathcal{C},\ \sum_{n=1}^N Y_n\le A\right\}.
$$

For every $X\in M^\Phi$ and every $A\in\mathbb{R}$,

$$
\pi_A(X)=B\quad\Longleftrightarrow\quad\rho_B(X)=A.
$$

## Depends on

- [Systemic risk measures with scenario-dependent allocations](systemic-risk-measures-with-scenario-dependent-allocations.md)

## Proof depends on

- [Regularity and uniqueness of systemic risk measures](regularity-and-uniqueness-of-systemic-risk-measures.md)


## Sources

- F. Biagini, J.-P. Fouque, M. Frittelli and T. Meyer-Brandis, “On fairness of systemic risk measures”, *Finance and Stochastics* 24(2) (2020), 513–564, <https://doi.org/10.1007/s00780-020-00417-4>; open-access version of record: <https://link.springer.com/content/pdf/10.1007/s00780-020-00417-4.pdf>: Section 4.1, Proposition 4.1(a) and its proof.
