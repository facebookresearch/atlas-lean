# Dolbeault vanishing through degree n minus one implies a domain of holomorphy

Let $U\subseteq\mathbb C^n$ be a domain. If $H^{0,q}_{\bar\partial}(U)=0$ for all $1\le q\le n-1$, then $U$ is a domain of holomorphy. That is, there are no fixed nonempty open sets $V\subseteq U\cap W$, with $W$ open and connected and meeting the complement of $U$, across which every holomorphic function on $U$ can be extended from $V$ to $W$. In dimension one the cohomology hypothesis is empty.

## Depends on

- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Domain of holomorphy in complex coordinate space](../complete-reinhardt-domains/domain-of-holomorphy.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [A ball of holomorphic agreement touching the boundary](../../../analytic-function-spaces/analytic-continuation-and-monodromy/a-ball-of-holomorphic-agreement-touching-the-boundary.md): the interior comparison ball, in a component of the overlap and touching the boundary of $U$ at a point of $W$, on which every pair of functions agreeing on $V$ agrees (Exercise 4.5.8, p. 150).
- [Two consecutive ambient vanishings imply vanishing on a hyperplane section](vanishing-in-a-hyperplane-section.md): choose the complex hyperplane through the contact point containing the radial normal to the interior comparison ball. Then the ball has a nonempty slice approaching the contact point; apply the vanishing range on this hyperplane and induct on the slice components.
- [Vanishing one degree higher permits extension of a closed form from a hyperplane](extension-of-closed-forms.md): a nonextendible holomorphic slice function lifts to the ambient domain using the vanishing in degree (0,1). An ambient continuation agreeing on the interior ball would restrict to the forbidden slice continuation.

## Expansion

Attach the componentwise induction producing a slice function that cannot extend through its boundary point in the proof of Theorem 4.5.6, pp. 149–150. Include the one-variable domain-of-holomorphy base case on p. 149 and passage to components of the slice using Exercise 4.4.7, p. 139.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.5, Theorem 4.5.6 and its proof, pp. 149–150; the domain-of-holomorphy quantifiers are restated on p. 149.
