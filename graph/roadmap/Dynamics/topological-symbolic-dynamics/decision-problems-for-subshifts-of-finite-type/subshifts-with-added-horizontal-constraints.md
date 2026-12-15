# Subshifts with added horizontal constraints

Let $\mathcal{A}$ be a finite alphabet, let $H\subseteq\mathcal{A}^{\mathbb{Z}}$ be a one-dimensional [subshift of finite type](subshifts-of-finite-type-on-groups.md), and let $\mathcal{F}$ be a finite set of forbidden finite patterns over $\mathcal{A}$ in $\mathbb{Z}^2$. A pattern $f\in\mathcal{F}$ is a map $f\colon D_f\to\mathcal{A}$ with finite support $D_f\subseteq\mathbb{Z}^2$. Write

$$
X_{\mathcal{F}}=\{x\in\mathcal{A}^{\mathbb{Z}^2}:\text{ for every }f\in\mathcal{F}\text{ and }t\in\mathbb{Z}^2,\text{ there is }u\in D_f\text{ with }x_{t+u}\ne f(u)\}.
$$

The subshift $X_{\mathcal{F}}$ with added horizontal constraints from $H$ is

$$
X_{H,\mathcal{F}}=\{x\in X_{\mathcal{F}}:(x_{k,j})_{k\in\mathbb{Z}}\in H\text{ for every }j\in\mathbb{Z}\}.
$$

The alphabet $\mathcal{A}$, the subshift $H$, the forbidden family $\mathcal{F}$, and each support $D_f$ are allowed to be empty.

## Depends on

- [Subshifts of finite type on a finitely generated group](subshifts-of-finite-type-on-groups.md)

## Proof depends on

None.

## Sources

S. J. Esnay and M. Sablik, Parametrization by horizontal constraints in the study of algorithmic properties of $\mathbb{Z}^2$-subshifts of finite type, Discrete and Continuous Dynamical Systems 43, no. 5, 2002–2046, 2023, https://doi.org/10.3934/dcds.2023001; read in arXiv:2203.00434v2: Section 1.3, definition of added horizontal constraints.
