# Dual representation of systemic risk measures

Let $\rho_B$ be the [systemic risk measure with scenario-dependent allocations](systemic-risk-measures-with-scenario-dependent-allocations.md) on $M^\Phi$, under the standing assumptions in its definition, with admissible allocations $\mathcal{C}=\mathcal{C}_0\cap M^\Phi$ on $(\Omega,\mathcal{F},P)$. Assume $N\ge1$ and equip $M^\Phi$ with the finite product of the Luxemburg norm topologies on its component hearts.

Write $L^{\Phi^*}_+$ for the nonnegative cone in $\prod_{n=1}^N L^{\varphi_n^*}$, where

$$
\varphi_n^*(y)=\sup_{x\in\mathbb{R}}(xy-\varphi_n(x)),\qquad
L^{\varphi_n^*}=\left\{Z:\ E[\varphi_n^*(cZ)]<\infty\text{ for some }c>0\right\}.
$$

For vectors $Q=(Q_1,\ldots,Q_N)$ of finite nonnegative [measures](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) with $Q_n\ll P$ and $dQ/dP=(dQ_1/dP,\ldots,dQ_N/dP)\in L^{\Phi^*}_+$, define

$$
\mathcal{A}_B=\left\{Z\in M^\Phi:\ \sum_{n=1}^N E[u_n(Z_n)]\ge B\right\},\qquad
\alpha_B(Q)=\sup_{Z\in\mathcal{A}_B}\sum_{n=1}^N E_{Q_n}[-Z_n],
$$

$$
\operatorname{dom}(\alpha_B)=\left\{Q=(Q_1,\ldots,Q_N):\ Q_n\ll P\text{ for every }n,\ dQ/dP\in L^{\Phi^*}_+,\ \alpha_B(Q)<+\infty\right\}.
$$

Set

$$
\mathcal{D}=\operatorname{dom}(\alpha_B)\cap\left\{Q:\ \frac{dQ}{dP}\in L^{\Phi^*}_+,\ Q_n(\Omega)=1\text{ for every }n,\ \sum_{n=1}^N\bigl(E_{Q_n}[Y_n]-Y_n\bigr)\le0\text{ for every }Y\in\mathcal{C}_0\cap M^\Phi\right\}.
$$

For every $X\in M^\Phi$, the maximum is attained and

$$
\rho_B(X)=\max_{Q\in\mathcal{D}}\left(\sum_{n=1}^N E_{Q_n}[-X_n]-\alpha_B(Q)\right).
$$

Let $e_i$ denote the $i$th coordinate vector of $\mathbb{R}^N$, and let $\mathbf{1}_A$ denote the indicator of $A\in\mathcal{F}$. If distinct $i,j\in\{1,\ldots,N\}$ satisfy $\pm(e_i\mathbf{1}_A-e_j\mathbf{1}_A)\in\mathcal{C}$ for every $A\in\mathcal{F}$, then

$$
\mathcal{D}=\operatorname{dom}(\alpha_B)\cap\left\{Q:\ \frac{dQ}{dP}\in L^{\Phi^*}_+,\ Q_n(\Omega)=1\text{ for every }n,\ Q_i=Q_j,\ \sum_{n=1}^N\bigl(E_{Q_n}[Y_n]-Y_n\bigr)\le0\text{ for every }Y\in\mathcal{C}\right\}.
$$

If $\pm(e_i\mathbf{1}_A-e_j\mathbf{1}_A)\in\mathcal{C}$ for every $i,j\in\{1,\ldots,N\}$ and every $A\in\mathcal{F}$, then

$$
\mathcal{D}=\operatorname{dom}(\alpha_B)\cap\left\{Q:\ \frac{dQ}{dP}\in L^{\Phi^*}_+,\ Q_1(\Omega)=1,\ Q_n=Q_1\text{ for every }n\right\}.
$$

## Depends on

- [Systemic risk measures with scenario-dependent allocations](systemic-risk-measures-with-scenario-dependent-allocations.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Regularity and uniqueness of systemic risk measures](regularity-and-uniqueness-of-systemic-risk-measures.md)
- [Biagini–Frittelli extension of the Namioka–Klee theorem](biagini-frittelli-extension-of-the-namioka-klee-theorem.md)

## Expansion

- Prove that the capital-requirement duality results of Frittelli and Scandolo, Propositions 3.9 and 3.11, apply to the convex cone $\mathcal{C}$ on $M^\Phi$ (used without proof in Biagini, Fouque, Frittelli and Meyer-Brandis, 2020, proof of Proposition 3.1, citing Frittelli and Scandolo, 2006, Propositions 3.9 and 3.11).
- Prove that the continuous dual of $M^\Phi$ in this product Luxemburg topology is the Orlicz space $L^{\Phi^*}$ (used without proof in Biagini, Fouque, Frittelli and Meyer-Brandis, 2020, proof of Proposition 3.1).

## Sources

- F. Biagini, J.-P. Fouque, M. Frittelli and T. Meyer-Brandis, “On fairness of systemic risk measures”, *Finance and Stochastics* 24(2) (2020), 513–564, <https://doi.org/10.1007/s00780-020-00417-4>; open-access version of record: <https://link.springer.com/content/pdf/10.1007/s00780-020-00417-4.pdf>: Section 3, Proposition 3.1, (3.1)–(3.3), items (i)–(ii) and proof of Proposition 3.1.
