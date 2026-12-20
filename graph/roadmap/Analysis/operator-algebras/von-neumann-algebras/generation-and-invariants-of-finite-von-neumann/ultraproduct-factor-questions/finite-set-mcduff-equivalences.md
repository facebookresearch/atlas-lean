# McDuff equivalences for II$_1$ factors

Let $(N,\tau)$ be a II$_1$ factor. Fix a nonprincipal ultrafilter $\mathcal U$ on $\mathbb N$, and identify $N$ with its diagonal image in the tracial ultrapower $N^{\mathcal U}$. For a subset $S$ of $N^{\mathcal U}$, $W^*(S)$ is the von Neumann algebra it generates, and $W^*(S)'\cap N^{\mathcal U}$ is its relative commutant. Write $M_2(\mathbb C)$ for the algebra of $2\times2$ complex matrices. Let $R$ denote the hyperfinite II$_1$ factor, and write $N\overline\otimes R$ for the von Neumann algebra tensor product. Consider the following conditions:

1. $N$ is [McDuff](finite-set-mcduffness.md) in the finite-set sense.
2. For every countable subset $S\subseteq N$, the algebra $W^*(S)'\cap N^{\mathcal U}$ contains a copy of $M_2(\mathbb C)$.
3. For every finite subset $S\subseteq N^{\mathcal U}$, the algebra $W^*(S)'\cap N^{\mathcal U}$ contains a copy of $M_2(\mathbb C)$.
4. For every countable subset $S\subseteq N^{\mathcal U}$, the algebra $W^*(S)'\cap N^{\mathcal U}$ contains a copy of $M_2(\mathbb C)$.
5. There is an ultrafilter $\mathcal V$ on an index set $I$, which may be uncountable, such that $N'\cap N^{\mathcal V}$ contains a copy of $M_2(\mathbb C)$. Here $N$ is embedded diagonally in $N^{\mathcal V}$.
6. The [central-sequence algebra](central-sequence-algebra.md) $C_{\mathcal U}(N)=N'\cap N^{\mathcal U}$ contains a copy of $M_2(\mathbb C)$.
7. $C_{\mathcal U}(N)$ is noncommutative.
8. There is a von Neumann algebra isomorphism $N\cong N\overline\otimes R$.

Conditions 1–5 are equivalent for every II$_1$ factor $N$. If $N$ is separable, all eight conditions are equivalent.

## Depends on

- [Conventions for tracial ultraproduct questions](tracial-ultraproduct-conventions.md)
- [Finite-set McDuffness](finite-set-mcduffness.md)
- [Central-sequence algebra](central-sequence-algebra.md)

## Proof depends on

None.

## Expansion

- Prove that $N$ is McDuff in the finite-set sense if and only if $\sigma'_n(N)=0$ for every $n\ge1$, where $\sigma'_n(N)=\sup_{x_1,\ldots,x_n}\inf_y\bigl(\|yy^*y-y\|_2+\|y^*y+yy^*-I\|_2+\sum_{j=1}^n\|[x_j,y]\|_2\bigr)$, with $x_1,\ldots,x_n$ and $y$ ranging over the operator-norm unit ball of $N$, $\|x\|_2=\tau(x^*x)^{1/2}$, $[x,y]=xy-yx$ and $I$ the unit of $N$ (Farah, Hart and Sherman, proof of Proposition 3.9, citing Sherman, Remark 2.12).
- Prove that conditions 1–5 are equivalent for every II$_1$ factor (Farah, Hart and Sherman, proof of Proposition 3.9, by arguments the source calls similar to its Propositions 3.6 and 3.7(3)).
- Prove that for a separable II$_1$ factor, conditions 6, 7 and 8 are equivalent (Farah, Hart and Sherman, proof of Proposition 3.9, citing McDuff).

## Sources

- I. Farah, B. Hart and D. Sherman, [Model theory of operator algebras III: elementary equivalence and II$_1$ factors](https://doi.org/10.1112/blms/bdu012), *Bulletin of the London Mathematical Society* **46** (2014), 609–628. Locator: Section 3.2.3, Proposition 3.9, including its arbitrary-factor clause, and its proof; version read: [arXiv:1111.0998v1](https://arxiv.org/abs/1111.0998v1), Section 3.2.3, Proposition 3.9(1)–(6).
