# Adding a transcendental multiple enlarges every nonzero finite-dimensional subspace

Let $L/F$ be a field extension, let $a\in L$ be transcendental over $F$, and let $V\subseteq L$ be a nonzero finite-dimensional $F$-linear subspace. Then $aV\not\subseteq V$, and hence

$$
\dim_F(V+aV)>\dim_F V .
$$

Moreover $\dim_F(aV)=\dim_F V$: it is adding the multiple $aV$ to $V$ that enlarges $V$, not the multiplication by $a$, which preserves the dimension. For $V=\{0\}$, $V+aV=V$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Algebraic element](../../extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md), for transcendental elements
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [A linearly independent family is no larger than a finite spanning set](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)

## Expansion

The proof shows that $aV\subseteq V$ would give a nonzero polynomial over $F$ vanishing at $a$. A source check compares the statement with the cited article.

## Sources

- Christine Bachoc, Oriol Serra and Gilles Zémor, *An analogue of Vosper’s theorem for extension fields*, *Math. Proc. Cambridge Philos. Soc.* **163** (2017), no. 3, 423–452, DOI `10.1017/S0305004117000044`, arXiv:1501.00602v2, §2 (not read; unverified), as background on progression bases.

The statement and its proof are derived here.
