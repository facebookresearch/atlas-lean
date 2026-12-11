# Conjugate symmetry and holomorphy of the volume Bergman kernel

On a domain $U\subseteq\mathbb C^n$ one has $K_U(z,\bar w)=\overline{K_U(w,\bar z)}$. As a function of the actual points $z,w\in U$, the kernel is holomorphic in $z$ and antiholomorphic in $w$. As a function of $(z,\bar w)$ it is holomorphic on $U\times U^*$.

## Depends on

- [The volume Bergman kernel and the conjugate domain](kernel-convention.md)
- [The volume Bergman space of a domain in several variables](square-integrable-holomorphic-functions.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): use the product of the domain and its coordinatewise conjugate.

## Proof depends on

- [The Bergman kernel represents interior evaluation by a volume integral](kernel-reproducing-evaluation.md): the representing vector is holomorphic in its argument. Reproduce the representing vectors against one another, then use conjugate symmetry of the inner product to exchange the variables.
- [The Bergman norm controls the supremum on every compact subset](compact-evaluation-bound.md) and [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md): on compact sets $C,D\subset U$, $|K_U(z,\bar w)|=|k_w(z)|\le C_C\|k_w\|\le C_C C_D$ for $z\in C$, $w\in D$, since $\|k_w\|$ is the norm of evaluation at $w$.

## Expansion

Attach the local implication from separate holomorphy and a local bound to joint complex differentiability on an open product, in the convention of Definition 1.1.2, p. 14, as applied after Proposition 5.2.2, p. 162.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.2, Proposition 5.2.2, its proof, and the following observation on joint holomorphy, p. 162. See also §1.1, Definition 1.1.2, p. 14.
