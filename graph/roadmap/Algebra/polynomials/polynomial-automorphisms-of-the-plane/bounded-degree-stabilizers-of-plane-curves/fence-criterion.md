# When the stabilizer of a plane curve has bounded degree

Let $k$ be a field and $\Gamma\subset\mathbb A^2_k$ a reduced closed curve. Its stabilizer consists of the polynomial automorphisms of the plane defined over $k$ that send $\Gamma$ onto itself as a curve. In coordinates, if $G(x,y)=0$ is a reduced equation for $\Gamma$, the corresponding automorphisms of $k[x,y]$ preserve the ideal $(G)$.

A **fence** is a curve with equation $F(x)=0$ for a nonconstant square-free polynomial $F\in k[x]$. The degree of a plane automorphism $(P,Q)$ is the larger of the total degrees of its two coordinate polynomials.

The stabilizer of $\Gamma$ has bounded degree—that is, one bound works for all its elements—if and only if no polynomial $k$-automorphism of $\mathbb A^2_k$ sends $\Gamma$ onto a fence. Here bounded degree is equivalent to being an algebraic subgroup: in the degree filtration a subgroup is algebraic when it is closed and has bounded degree, and the curve stabilizer is closed.

## Depends on

- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md) and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for polynomial coordinate pairs and their composition by substitution. An automorphism has a polynomial inverse.
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md), applied to the action on reduced closed curves: the object fixed is the curve, not each point on it.
- Blanc–Stampfli, §1, pp. 1–2 of the author version, for reduced plane curves, fences, and closed subgroups in the degree filtration.

## Proof depends on

- Blanc–Stampfli, Theorem 1(i), p. 2: the stabilizer of a fence permits a triangular automorphism with an arbitrary polynomial added to the second coordinate. This gives unbounded degrees in fence coordinates. A fixed polynomial conjugation preserves boundedness, by the degree bound for composition.
- Blanc–Stampfli, Corollary 3.9 and proof of Theorem 1, p. 13: for a curve not equivalent to a fence, a change of completion makes its stabilizer act by automorphisms of the completed pair. Lemma 2.6, p. 4, identifies the two possible ambient groups as affine automorphisms or triangular automorphisms of bounded degree.
- [Fence stabilizers contain shears of unbounded degree](fence-shears-unbounded-degree.md)
- [Degree bounds for automorphisms of natural completions](natural-completion-degree-bounds.md)

## Expansion


For a fence, use the shears to obtain unbounded degrees and use the composition bound to transport unboundedness through a fixed polynomial conjugation. For a curve not equivalent to a fence, it remains to explain how Blanc–Stampfli’s Corollary 3.9 gives one change of coordinates and one natural completion in which every stabilizer element extends to a boundary-preserving automorphism. The degree bound for that completion then applies to the whole stabilizer and transports back to the original coordinates.

## Sources

- Jérémy Blanc and Immanuel Stampfli, [*Automorphisms of the plane preserving a curve*](https://doi.org/10.14231/AG-2015-009), *Algebraic Geometry* **2** (2015), no. 2, 193–213. Locators refer to [arXiv:1304.2549v2](https://arxiv.org/pdf/1304.2549v2): §1, p. 1, for the conventions; Theorem 1, final equivalence, p. 2; proof on p. 13.
