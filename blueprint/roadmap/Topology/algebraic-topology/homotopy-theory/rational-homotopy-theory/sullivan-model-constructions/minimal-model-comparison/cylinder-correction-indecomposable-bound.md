# Cylinder corrections on indecomposables

Let $M,N$ be finite-type nilpotent minimal Sullivan algebras and use a degree-ordered generator basis $(v_i)$ for $M$. For a homotopy $H:C(M)\to N$ from $f_0$ to $f_1$ and a degree $n$ generator $v_i$, its earlier correction $p_i$ satisfies

$$
Q(f_1)(v_i)-Q(f_0)(v_i)=[H(p_i)]\in
\operatorname{span}_{\mathbb Q}\{Q(f_0)(v_j),Q(f_1)(v_j):j<i,\ |v_j|=n\}.
$$

Here $[\,\cdot\,]$ is the image in $Q(N)$.

## Proof sketch

Every earlier endpoint variable has degree at most $n$, and every earlier suspension variable has degree at most $n-1$. Expand the homogeneous degree $n$ polynomial $p_i$ in these variables. Zero-degree suspension values lie in $N^0=\mathbb Q$. A monomial with two positive-degree factors maps into $(N^+)^2$. A monomial with exactly one positive-degree factor of total degree $n$ can only use an earlier endpoint variable of degree $n$, because an earlier suspension has smaller degree. This proves the span bound. Finally $dH(s_i)=f_1(v_i)-f_0(v_i)-H(p_i)$ has zero indecomposable image: for $n=1$ the suspension value is a scalar; for $n>1$ minimality makes its differential decomposable. This proves the equation.

## Depends on

- [Indecomposables of a minimal Sullivan algebra](minimal-sullivan-indecomposables.md)
- [Ordering minimal generators by degree](degree-ordered-minimal-generators.md)
- [Sullivan homotopy relative to the base](../homotopy-and-lifting/source-cochain-algebra-homotopy.md)

## Proof depends on

- [An algebraic cylinder for a positive free extension](../cylinders-and-contractible-pairs/sullivan-algebraic-cylinder.md)
- [Free graded-commutative algebras in positive degrees](../algebra-and-generators/free-graded-commutative-algebra.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 3.2/Definition 3.1 pp283–284, earlier suspension corrections; Theorem 2.2 p282, zero indecomposable differential; explicit degree-count comparison.
