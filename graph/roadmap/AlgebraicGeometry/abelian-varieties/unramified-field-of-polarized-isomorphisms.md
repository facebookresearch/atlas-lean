# An unramified field of polarized isomorphisms

Let $(A,\lambda)$ and $(B,\mu)$ be polarized abelian varieties over a number field $K$, both with semistable reduction at every finite place. Suppose they are isomorphic as polarized abelian varieties over $\overline K$. Put $M=|\operatorname{Aut}_{\overline K}(A,\lambda)|$.

There is a finite Galois extension $E/K$ in $\overline K$, unramified at every finite place and of degree at most $M!$, over which **every** geometric polarized isomorphism from $(A,\lambda)$ to $(B,\mu)$ is defined.

## Depends on

- [Polarization](rigidity-line-bundles-and-duality/polarization.md)
- [Abelian scheme](abelian-schemes/abelian-scheme.md), for abelian varieties
- [Semistable reduction theorem for abelian varieties](semistable-reduction-theorem.md), for semistable
  reduction over a discrete valuation ring
- A polarized isomorphism $u:(A,\lambda)\to(B,\mu)$ is a group isomorphism with $u^\vee\mu u=\lambda$.
- Unramified at finite places means that all ramification indices over nonzero primes are one.

## Proof depends on

- [Specialization of semi-abelian homomorphisms](specialization-of-semi-abelian-homomorphisms.md)
- [The automorphism group of a polarized abelian variety is finite](rigidity-line-bundles-and-duality/automorphisms-of-a-polarized-abelian-variety.md)
- [Néron model of an abelian variety](neron-model.md), for the extension of homomorphisms
- [Semistable reduction theorem for abelian varieties](semistable-reduction-theorem.md), for the identity
  component of the Néron model of a semistable abelian variety, which commutes with finite extensions of
  the field
- [Ramification index one and the inertia field](../../RingTheory/ramification/decomposition-and-inertia-groups/ramification-idx-eq-one-iff-le-inertia-f.md)
- A morphism between varieties over a number field defined over an algebraic closure is defined over some finite extension. Morphisms fixed by the Galois group of a finite Galois extension descend, and equalities can be tested after extension of scalars.
- Inertia at a place of a finite Galois extension acts trivially on the residue field. A finite permutation action has image of order at most the factorial of the size of its set.

## Expansion

Check the base extension statement for the identity component rather than the full Néron model. Use a finite Galois field of definition of all the isomorphisms. At each finite place compare every isomorphism with each inertia conjugate on the identity components, then take the fixed field of the kernel of the permutation action.

## Sources

- The Néron mapping property and compatibility of the identity components under base extension are stated on the linked pages on Néron models and semistable reduction.
