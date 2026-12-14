# Strong unique continuation

Let $n\ge1$ be an integer and write $B_R=\{x\in\mathbb R^n:|x|<R\}$. Here $-\Delta$ is the positive Laplacian on $\mathbb R^n$, and $(-\Delta)^a$ denotes its fractional power.

For every $\delta>0$ there is a constant $\varepsilon_{\delta,n}>0$, depending only on $\delta$ and $n$, such that the following holds. Let $V\in L^2_{\mathrm{loc}}(\mathbb R^n)$, and assume that for every $R>0$ there is a constant $c_R\ge0$ such that, for every $u\in H^2(\mathbb R^n)$,

$$
\int_{B_R}|V(x)|^2|u(x)|^2\,dx
\le\varepsilon_{\delta,n}\int_{\mathbb R^n}\left|(-\Delta)^{3/4-\delta}u(x)\right|^2\,dx
+c_R\int_{\mathbb R^n}|u(x)|^2\,dx.
$$

Let $\Psi\in H^2_{\mathrm{loc}}(\mathbb R^n)$ solve

$$
-\Delta\Psi+V\Psi=0.
$$

If $\Psi$ vanishes on a set of positive Lebesgue measure, or vanishes to infinite order at a point of $\mathbb R^n$, then $\Psi=0$ almost everywhere.

## Context

Graduate/research. The potential bound controls multiplication by $V$ using a fractional power of the Laplacian.

## Depends on

- [Vanishing to infinite order](vanishing-to-infinite-order.md)

## Proof depends on

- Garrigue's proof of Theorem 1.1, §2, including Step 4, “Proof that $\Psi=0$”.
- The singular-weight Carleman estimate imported in the revised arXiv version, §2, Step 3, from Garrigue's second paper.

## Expansion

Represent the steps of the proof in §2 as individual prerequisites. In particular, represent the Carleman result and its proof dependencies from Garrigue, *Unique continuation for many-body Schrödinger operators and the Hohenberg-Kohn theorem. II. The Pauli Hamiltonian*, Doc. Math. 25 (2020), Corollary 2.2 and footnote 1.

The revised arXiv version, §2, Step 3 and its footnote, records that the estimate needed for the original published weight was not known. It replaces that weight with $\phi(x)=-\ln|x|+(-\ln|x|)^{-1/2}$. The revised argument uses the later estimate; the original estimate alone does not settle this prerequisite.

The radius quantification in the linked vanishing definition also requires resolution.

## Sources

- Louis Garrigue, *Unique continuation for many-body Schrödinger operators and the Hohenberg-Kohn theorem*, Math. Phys. Anal. Geom. 21 (2018), article 27, §1.1, Theorem 1.1, and §2. Author's revised version: [arXiv:1804.07564v7](https://arxiv.org/abs/1804.07564v7), §1.1, Theorem 1.1, and §2, Step 3 and its correction footnote.
- Louis Garrigue, *Unique continuation for many-body Schrödinger operators and the Hohenberg-Kohn theorem. II. The Pauli Hamiltonian*, Doc. Math. 25 (2020), 869–898, Corollary 2.2 and footnote 1. [doi:10.4171/dm/765](https://doi.org/10.4171/dm/765).
