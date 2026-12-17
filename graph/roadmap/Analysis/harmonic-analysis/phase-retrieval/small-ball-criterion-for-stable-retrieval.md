# A small-ball criterion for stable phase retrieval

Let $(\Omega,\Sigma,\mu)$ be a probability space and let $X$ be a real Banach lattice of measurable functions, identified almost everywhere, with pointwise lattice operations. Its norm is monotone in absolute value: $|u|\le |v|$ almost everywhere implies $\|u\|_X\le\|v\|_X$ for $u,v\in X$. Suppose every measurable set $A$ has its indicator $\mathbf{1}_A$ in $X$, and for every $0<\varepsilon<1$ there is $\delta>0$ such that $\|\mathbf{1}_A\|_X>\delta$ whenever $\mu(A)>\varepsilon$. Let $E$ be a real linear subspace of $X$. If there are $1/2<\alpha\le 1$ and $\beta>0$ such that $\mu(\{\omega\in\Omega:|f(\omega)|\ge\beta\})\ge\alpha$ for every $f\in E$ with $\|f\|_X=1$, then there is a constant $C\ge1$ such that for all $f,g\in E$,

$$
\min_{\sigma\in\{-1,1\}}\|f-\sigma g\|_X\le C\bigl\||f|-|g|\bigr\|_X.
$$

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)

## Proof depends on

- [Banach-lattice characterization of phase retrieval via disjoint supports](banach-lattice-phase-retrieval-and-disjoint-support.md)

## Sources

- D. Freeman, T. Oikhberg, B. Pineau, and M. A. Taylor, Stable phase retrieval in function spaces, Math. Ann. 390 (2024), doi:10.1007/s00208-023-02758-9, arXiv:2210.05114v1, Section 4.3, Proposition 4.9 (pp. 28–29 in v1).
