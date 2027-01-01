# The prime spectrum of a Boolean ring is compact and Hausdorff

Let $B$ be a [Boolean ring](boolean-ring.md); the zero ring is allowed. Then its prime spectrum $\operatorname{Spec}(B)$, with the Zariski topology, is compact and Hausdorff. Moreover, the basic open sets

$$
D(b)=\{\mathfrak p\in\operatorname{Spec}(B):b\notin\mathfrak p\}\qquad(b\in B)
$$

form a basis of subsets that are both open and closed, and the complement of $D(b)$ is $D(1+b)$.

## Depends on

- [Boolean ring](boolean-ring.md)
- [Multiplication in a Boolean ring is commutative](commutative-multiplication.md), for the spectrum of $B$ as a commutative ring
- [Prime spectrum and residue fields of a ring](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/prime-spectrum-of-a-ring.md), for the Zariski topology and the basic opens
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Hausdorff space](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Clopen subsets of a topological space](../../../Topology/topological-spaces/clopen-sets/clopen-subsets-of-a-topological-space.md)

## Proof depends on

- [Doubling an element of a Boolean ring gives zero](adding-an-element-to-itself.md), for $b(1+b)=0$ and $b+(1+b)=1$
- [Reading route: core graduate commutative algebra](../../../RingTheory/ideals-and-constructions/core-commutative-algebra-reading-route.md), §1 for the quasi-compactness of the spectrum of a commutative ring (`PrimeSpectrum.compactSpace`) and its basis of basic opens

## Expansion

First compare the statement with Exercise (13.24) of the cited book. In Lean the parts exist: `MathlibExt/RingTheory/Spectrum/Prime/BooleanRing.lean` proves as private steps that the spectrum is Hausdorff (`boolean_spectrum_t2`), that every basic open is clopen (`boolean_basicOpen_isClopen`) and that its complement is the basic open of $1+b$ (`boolean_basicOpen_compl`), and compactness is Mathlib's `PrimeSpectrum.compactSpace`. A declaration for this page reuses or exposes these steps and does not prove them again.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (13.24), p. 80, with solution p. 207, for the topology of the prime spectrum of a Boolean ring.
