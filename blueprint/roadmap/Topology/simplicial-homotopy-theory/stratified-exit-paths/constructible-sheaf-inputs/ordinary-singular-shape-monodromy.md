# Ordinary monodromy for spaces locally of singular shape

Let $X$ be a paracompact space locally of singular shape. The ordinary constant-sheaf functor $\Gamma_X^*\colon\mathcal S\to\operatorname{Sh}(X;\mathcal S)$ has a left adjoint $\Gamma_{X,\sharp}$. On the sheaf represented by an open $U\subseteq X$, this left adjoint is the singular homotopy type $\operatorname{Sing}(U)$. In particular, its value on the terminal sheaf is the singular homotopy type of $X$.

## Depends on

- [Locally of singular shape](locally-of-singular-shape.md)

## Proof

The colimit-preserving extension of $U\mapsto\operatorname{Sing}(U)$ to presheaves has right adjoint $K\mapsto[U\mapsto\operatorname{Map}(\operatorname{Sing}(U),K)]$, by the Yoneda formula. For each open $U$, singular shape compares the ordinary constant-sheaf sections on $U$ with those on the CW complex $|\operatorname{Sing}(U)|$. On that CW complex the latter sections are the space of maps from its singular homotopy type to $K$. The realization–singular comparison on the geometric realization of a simplicial set gives the displayed map-space formula, naturally in $U$ and $K$. Thus the presheaf right adjoint takes values in ordinary sheaves and is naturally the constant-sheaf functor there. Restricting the left adjoint along the full inclusion of sheaves into presheaves gives the claimed adjunction. The formula on opens is the formula on representables, with $U=X$ giving the terminal object.

## Sources

- Peter J. Haine, Mauro Porta and Jean-Baptiste Teyssier, [*Exodromy beyond conicality*](https://doi.org/10.1112/topo.70091), 2026, Definition 1.3.7 and Example 1.3.9(2), for ordinary monodromy and the values of its left adjoint.
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Example A.4.18 and the beginning of the proof of Theorem A.4.19, for the ordinary constant-sheaf comparison.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Proposition 7.1.6.8 and its proof, for the constant-sheaf calculation on the CW realization.
