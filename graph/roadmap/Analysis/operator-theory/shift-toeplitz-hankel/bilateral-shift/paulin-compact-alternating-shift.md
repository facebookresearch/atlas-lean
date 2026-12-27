# Paulin’s compact shift with alternating weights

Let $a,b\in\mathbb C$ satisfy $0<|a|<1$ and $0<|b|<1$. For $j\in\mathbb Z$ set

$$
w_j=\begin{cases}
a^{|j|} & \text{if }j\text{ is even},\\
b^{|j|} & \text{if }j\text{ is odd}.
\end{cases}
$$

Let $T$ be the forward weighted shift on $\ell^2(\mathbb Z;\mathbb C)$,
so $(Tx)_{j+1}=w_jx_j$. Then $T$ has operator norm $1$, is compact and has
spectrum $\{0\}$. There is no nonzero $\lambda\in\mathbb C$ for which
$Tx=\lambda x$ has a nonzero solution.

## Depends on

- [Bilateral forward shift](bilateral-shift-clm.md)
- [Diagonal multiplication on a square-summable family](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md)
- [Operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md)
- [Two-sided invertibility](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Power norms of a bilateral weighted shift](power-norms-of-a-bilateral-weighted-shift.md)
- [Compactness of a bilateral weighted shift](compactness-of-a-bilateral-weighted-shift.md)
- [Coordinates of a diagonal operator](../../integral-and-multiplication/diagonal-operators/diagonal-clm-apply.md)
- [Fredholm alternative for compact operators and nonzero scalars](../../compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md)
- [Zero in the spectrum of an infinite-dimensional compact operator](../../compact-and-fredholm/spectrum-of-compact-operators/zero-mem-spectrum-of-is-compact-operator.md)

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=140), Université Paris-Sud and Université Paris-Saclay, 2018–2019, Exercise E.35, p. 140, and its solution, pp. 167–168, in the case $|a|,|b|<1$; Proposition 1.36(4)–(5), pp. 39–41.
