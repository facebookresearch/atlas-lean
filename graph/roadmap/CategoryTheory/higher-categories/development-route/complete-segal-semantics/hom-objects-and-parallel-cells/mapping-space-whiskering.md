# Precomposition and postcomposition on Segal mapping spaces

Let $W$ be a Reedy-fibrant Segal space and write $M(a,b)$ for its mapping space, the fibre of $(d_1,d_0)$ at the pair of objects $(a,b)$. Its homotopy category has the vertices of $W_0$ as objects and the sets $\pi_0 M(a,b)$ of path components as hom sets. For objects $w,x,y,z$ and a vertex $f\in M(x,y)$, composition defines two maps in the homotopy category of spaces:

$$
f_{\ast}:M(w,x)\to M(w,y),\qquad f^{\ast}:M(y,z)\to M(x,z).
$$

For $f_{\ast}$ insert $f$ as the second edge, and for $f^{\ast}$ insert it as the first. Invert the Segal comparison for two successive edges with the three objects fixed, then take the long edge. On components these operations send $[u]$ to $[f\circ u]$ and $[v]$ to $[v\circ f]$, respectively.

For $g\in M(y,z)$ and any composite $g\circ f$, the laws in the homotopy category are

$$
(g\circ f)_{\ast}=g_{\ast}\circ f_{\ast},\qquad (g\circ f)^{\ast}=f^{\ast}\circ g^{\ast}.
$$

The identity $s_0x$ acts by the identity on $M(x,x)$ on both sides. For every arrow, composition on either side with the appropriate identity returns its component. If $[f]$ is invertible in the homotopy category of $W$, both $f_{\ast}$ and $f^{\ast}$ are weak equivalences of spaces.

This is a one-direction statement: for a slice of a multi-fold diagram use $W$ with the other coordinates fixed and with the indicated Reedy fibrancy.

## Depends on

- [The hom object as an endpoint fibre](endpoint-hom-fibre.md)
- [Segal and complete Segal-space presentations](../../../../../Topology/simplicial-homotopy-theory/development-route/complete-segal-presentations.md)
- [Category](../../../../categories-and-functors/category.md)

## Proof depends on

- [Diagram model structures and realization](../../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)

## References

- Charles Rezk, [*A model for the homotopy theory of homotopy theory*](https://arxiv.org/pdf/math/9811037v3#page=25), *Transactions of the American Mathematical Society* 353 (2001), arXiv:math/9811037v3, §§5.1, 5.3, Proposition 5.4 and §5.5 (pp. 11–13) for fixed-endpoint composition and the homotopy category; §11.2, Propositions 11.3–11.4 and Corollary 11.5 (p. 25) for the two actions.
