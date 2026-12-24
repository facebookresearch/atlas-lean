# A Boolean ring as continuous two-valued functions

Let $B$ be a commutative ring with identity in which $b^2=b$ for every $b\in B$; the zero ring is allowed. Its prime spectrum $X=\operatorname{Spec}(B)$, with the Zariski topology, is compact and Hausdorff. Give the two-element field $\mathbb F_2$ the discrete topology. The ring $C(X,\mathbb F_2)$ consists of the continuous maps, with addition and multiplication taken pointwise.

There is a ring isomorphism from $B$ onto $C(X,\mathbb F_2)$. Explicitly, $b$ maps to the function that takes the value $0$ at a prime ideal containing $b$ and the value $1$ at every other prime ideal. Its set of ones is the basic open set

$$D(b)=\{\mathfrak p\in X:b\notin\mathfrak p\}.$$

Equivalently, $b\mapsto D(b)$ identifies $B$ with the ring of all subsets of $X$ that are both open and closed. In that ring addition is symmetric difference and multiplication is intersection. Thus the function representation is onto the **continuous** functions; it does not assert that every function on the underlying set is continuous.

## Depends on

- [Boolean ring](boolean-ring.md)
- [Reading route: core graduate commutative algebra](../../../RingTheory/ideals-and-constructions/core-commutative-algebra-reading-route.md), §1 for the prime spectrum, Zariski topology and basic opens.
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Hausdorff space](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md), for a subset that is closed as well as open.
- [The ring of a Boolean algebra](ring-from-a-boolean-algebra.md), for intersection and symmetric difference on clopen sets.

## Proof depends on

- [Prime quotients of Boolean rings are two-element fields](quotient-at-a-prime.md), for the addition rule at each prime.
- [Finitely generated ideals of a Boolean ring are principal](finitely-generated-ideals.md), used to identify the clopens in the solution to (13.24).
- [Reading route: core graduate commutative algebra](../../../RingTheory/ideals-and-constructions/core-commutative-algebra-reading-route.md), §1 for quasi-compactness of the spectrum and its basic opens as a basis.
- [The radical of an ideal is the intersection of the prime ideals containing it](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md), applied to the zero ideal for injectivity.

## Expansion

Supply the Boolean-spectrum separation and clopen characterization used in (13.24), the identification of clopens with continuous characteristic functions in (1.2), and the basic-open identities and vanishing of the Boolean nilradical used in the solution to (13.25).

## Related results

- [Stone representation theorem](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/stone-representation-theorem.md), for an embedding of a Boolean algebra into a power set. Here the representing space is specified and the map is onto its clopen sets.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PrimeSpectrum.isIdempotentElemEquivClopens](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L1402 "PrimeSpectrum.isIdempotentElemEquivClopens"), the order isomorphism from the idempotents of any commutative ring with identity to the clopen subsets of its prime spectrum.

## Sources

- Stone’s representation for Boolean rings is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (13.25), printed p. 80, with solution p. 207. See also (1.2), pp. 1–2, for characteristic functions and the clopen-set operations, and Exercise (13.24), p. 80, with solution p. 207, for the topology of the Boolean prime spectrum.
