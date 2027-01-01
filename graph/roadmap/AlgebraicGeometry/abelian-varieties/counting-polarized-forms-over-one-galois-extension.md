# Counting polarized forms over one Galois extension

Let $(A,\lambda)$ be a polarized abelian variety over a number field $K$ and let $E/K$ be a finite Galois extension. Write $m=|\operatorname{Aut}_E(A_E,\lambda_E)|$. There are at most $m^{[E:K]}$ polarized $K$-isomorphism classes of polarized abelian varieties over $K$ that become isomorphic to $(A,\lambda)$ over $E$. No reduction hypothesis is needed.

## Depends on

- [Polarization](rigidity-line-bundles-and-duality/polarization.md)
- [Abelian scheme](abelian-schemes/abelian-scheme.md), for abelian varieties
- A polarized isomorphism $u:(A,\lambda)\to(B,\mu)$ is a group isomorphism with $u^\vee\mu u=\lambda$.
- The Galois group acts on morphisms between base changes of varieties over $K$ by applying the field automorphism to their coefficients.

## Proof depends on

- [The automorphism group of a polarized abelian variety is finite](rigidity-line-bundles-and-duality/automorphisms-of-a-polarized-abelian-variety.md)
- A morphism between varieties over a number field defined over an algebraic closure is defined over some finite extension. Morphisms fixed by the Galois group of a finite Galois extension descend, and equalities can be tested after extension of scalars.
- There are $m^s$ set maps from an $s$-element set to an $m$-element set.

## Expansion

Check the direction of the isomorphism in the descent argument. For each form $B$ choose a polarized isomorphism $u:A_E\to B_E$ and record $\sigma\mapsto u^{-1}\sigma(u)$. Show that equal records imply a polarized isomorphism over $K$. No claim that every set map occurs is needed.

## Sources

- The bound follows from Galois descent of morphisms and the linked finiteness theorem for polarized automorphisms.
