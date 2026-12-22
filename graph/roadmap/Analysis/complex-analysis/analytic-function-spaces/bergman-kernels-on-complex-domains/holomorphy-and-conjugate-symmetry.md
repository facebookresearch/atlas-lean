# Conjugate symmetry and holomorphy of the volume Bergman kernel

On a domain $U\subseteq\mathbb C^n$ one has $K_U(z,\bar w)=\overline{K_U(w,\bar z)}$. As a function of the actual points $z,w\in U$, the kernel is holomorphic in $z$ and antiholomorphic in $w$. As a function of $(z,\bar w)$ it is holomorphic on $U\times U^*$.

## Depends on

- [The volume Bergman kernel and the conjugate domain](kernel-convention.md)
- [The volume Bergman space of a domain in several variables](square-integrable-holomorphic-functions.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): use the product of the domain and its coordinatewise conjugate.

## Proof depends on

- [The Bergman kernel represents interior evaluation by a volume integral](kernel-reproducing-evaluation.md): the representing vector is holomorphic in its argument. Reproduce the representing vectors against one another, then use conjugate symmetry of the inner product to exchange the variables.
- [The volume Bergman kernel is bounded on compact products](compact-product-bound.md): supplies local boundedness in the conjugate coordinates without assuming joint holomorphy.

## Expansion


The compact-product bound supplies local boundedness on $U\times U^*$. Attach the criterion in Definition 1.1.2 (p. 14) for a locally bounded function that is holomorphic in each coordinate, then apply it to the slices from Proposition 5.2.2 to obtain the joint holomorphy stated after that proposition (p. 162).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.2, Proposition 5.2.2, its proof, and the following observation on joint holomorphy, p. 162. See also §1.1, Definition 1.1.2, p. 14.
