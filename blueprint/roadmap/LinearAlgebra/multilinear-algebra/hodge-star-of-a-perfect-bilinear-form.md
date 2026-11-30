# The Hodge star of a perfect bilinear form

Let $R$ be a commutative ring, $M$ a finite free $R$-module of rank $n$, and $B:M\times M\to R$ a bilinear form for which $x\mapsto B(x,-)$ is bijective onto $M^*$. Fix a linear isomorphism $v:\bigwedge^n M\to R$ and natural numbers $k,l$ with $k+l=n$. The Hodge star is the linear isomorphism

$$
\bigwedge^k M \longrightarrow (\bigwedge^l M)^* \longrightarrow \bigwedge^l M.
$$

The first arrow sends $x$ to $y\mapsto v(x\wedge y)$, the perfect complementary-degree wedge pairing. The second is the inverse of $z\mapsto B_l(z,-)$, where $B_l$ is the bilinear form induced by $B$ on the $l$th exterior power. On wedges of $l$ factors its value is the determinant of their matrix of pairings. Equivalently, $B_l(\star x,y)=v(x\wedge y)$ for every $y\in\bigwedge^l M$: the form on the left is in the *output* degree, and $x$ is the *first* wedge factor on the right. Neither symmetry nor a unit-length volume element is assumed.

## Sources

- Mathlib, [the algebraic Hodge star](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/ExteriorPower/HodgeStar.lean#L47 "exteriorPower.hodgeStar").
