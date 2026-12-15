# Hard Lefschetz theorem and Hodge–Riemann relations for every ample class

Let $M$ be a loopless matroid of rank $r + 1$ on the ground set $E = \{0, 1, \dots, n\}$, let
$\deg$ be its [degree map](is-degree-map.md) on the [Chow ring](chow-ring.md) $A^*(M)_\mathbb{R}$,
with [graded pieces](graded-piece.md) $A^q(M)_\mathbb{R}$, and let $\ell \in A^1(M)_\mathbb{R}$ be an
[ample class](nef-and-ample-classes.md), the class of a strictly convex piecewise linear function on
the [Bergman fan](bergman-fan.md) $\Sigma_M$. Then for every integer $q$ with $2q \le r$:

1. (Hard Lefschetz theorem) multiplication by $\ell^{r-2q}$ is a bijection
   $A^q(M)_\mathbb{R} \to A^{r-q}(M)_\mathbb{R}$, $a \mapsto \ell^{r-2q} a$;
2. (Hodge–Riemann relations) the symmetric bilinear form
   $(a_1, a_2) \mapsto (-1)^q \deg(a_1 \, \ell^{r-2q} \, a_2)$ on $A^q(M)_\mathbb{R}$ is positive
   definite on the primitive subspace $\{a \in A^q(M)_\mathbb{R} : \ell^{r-2q+1} a = 0\}$.

## Expansion

This node is still to be broken down. Adiprasito, Huh and Katz prove it in Sections 5 to 8 of their
article: the Chow ring of a fan and the degree map (Sections 5 and 6), Poincaré duality algebras,
the hard Lefschetz property and the Hodge–Riemann relations (Section 7), and the lexicographic
induction on the rank and on order filters through matroidal flips that proves Theorem 8.8
(Section 8, pp. 54–55).

## Depends on

- [Nef and ample classes in the Chow ring of a matroid](nef-and-ample-classes.md), for ample
  classes
- [Bergman fan of a matroid](bergman-fan.md), for the fan $\Sigma_M$
- [The Chow ring $A^*(M)_\mathbb{R}$ of a matroid](chow-ring.md), for the ring
- [Graded piece $A^q(M)_\mathbb{R}$ of the Chow ring](graded-piece.md), for the graded pieces
- [Degree map of a matroid of rank $r + 1$](is-degree-map.md), for $\deg$

## Background

- [Hard Lefschetz theorem for matroids](hard-lefschetz.md) and
  [Hodge–Riemann relations for matroids](hodge-riemann.md): the source's Theorem 1.4, for the
  classes $\ell(c)$ of strictly submodular functions $c$ (pp. 4 and 54).

## Sources

- K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
  (2018), 381–452, read in arXiv:1511.02888v2, <https://arxiv.org/abs/1511.02888>: Section 2.1,
  p. 5, and Section 3.1, p. 8 (the ground set), Theorem 8.8 for the order filter $P = P_M$ of all
  nonempty proper flats, p. 54, with its proof, pp. 54–55, in the terms of Definitions 7.3 and 7.4
  (Lefschetz operator, Hodge–Riemann form, primitive subspace, $\mathrm{HL}(\ell)$ and
  $\mathrm{HR}(\ell)$) and Definition 7.14, p. 46 (the hard Lefschetz property and the
  Hodge–Riemann relations of a fan, for all $\ell$ in its ample cone); Theorem 1.4, p. 4, and the
  sentence after Theorem 8.8, p. 54 (the case of strictly submodular functions). The arXiv version
  was read; it was not confirmed against the published text.
