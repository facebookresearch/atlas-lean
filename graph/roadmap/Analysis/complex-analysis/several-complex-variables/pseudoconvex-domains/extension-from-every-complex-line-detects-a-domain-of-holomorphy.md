# Extension from every complex line implies a domain of holomorphy

Let $U\subseteq\mathbb C^n$ be a domain, that is, nonempty, open, and connected. Suppose that for every complex affine line $L$ and every holomorphic function $f$ on $U\cap L$ there is a holomorphic $F$ on $U$ with $F|_{U\cap L}=f$. Holomorphicity on the section is taken in a complex coordinate on $L$; the section is not assumed connected. Then $U$ is a domain of holomorphy.

In this conclusion there is no pair of nonempty open sets $V,W\subseteq\mathbb C^n$ with $W$ connected, $V\subseteq U\cap W$, and $W\not\subseteq U$ for which **every** holomorphic function on $U$ agrees on $V$ with a holomorphic function on $W$. The hypothesis is extension *from* a line section to the original domain, not continuation of every ambient function *along* a line.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): openness in the ambient complex space and relative openness on the line.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): connectedness is required of the original domain and the comparison set $W$, not of every line section.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability defines the holomorphic functions here.

## Proof depends on

- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): in the preceding restriction argument, agreement on the proposed common extension patch propagates to the connected component of $U\cap W$ containing that patch. Restricting an ambient extension to the line would then continue the chosen section function across its boundary point.

## Expansion

Attach the proof posed as an exercise in Exercise 4.5.9: adapt the boundary-contact argument on pp. 149–150 to a line meeting the contact ball, choose section data singular at the contact point, and show that an ambient extension yields the forbidden continuation on that line.

## Related topics

- [Pseudoconvex domains](is-pseudoconvex-domain.md): the hull criterion describes the domain using compact sets; this sufficient condition is formulated using holomorphic extension of data from lines.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=150), v4.5 (December 9, 2026), §4.5, Theorem 4.5.7 and the paragraph immediately before it, p. 150; the restriction argument for Theorem 4.5.6 is on pp. 149–150. The proof of Theorem 4.5.7 is posed as an exercise in Exercise 4.5.9, p. 150. The definition of a domain of holomorphy is [Definition 2.1.1, p. 47](https://www.jirka.org/scv/scv.pdf#page=47).
