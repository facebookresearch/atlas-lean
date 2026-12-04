# The even residue pairing computes the graph-domain index of any matrix idempotent

For even invertible residue data with separable H, choose even n≥2 with n>d+1. For any idempotent e∈M_r(A), r≥1, the normalized pairing satisfies

$$P_\Phi(e)=\operatorname{ind}\bigl(D_{e,+}:e(\operatorname{Dom}(D_r)\cap H_+^r)\to eH_-^r, x\mapsto eD_rx\bigr).$$

The operator is closed Fredholm on this literal graph domain; no self-adjointness of e is assumed.

## Proof sketch

The bounded residue index theorem evaluates Phi on the original idempotent e with its actual normalized initial correction. The represented matrix e lies in the even graph algebra. Apply the arbitrary-idempotent phase/graph comparison to D_r. The range projection used in the proof need not lie in M_r(A); Phi is evaluated only at e throughout.

## Depends on

- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [The spectral residue cochain](../residue-cocycles/spectral-residue-cocycle.md)
- [The finite normalized even periodic pairing](../../../cyclic-cohomology/normalized-periodic-pairings/normalized-even-periodic-pairing.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The graph-Hilbert realization of a closed Fredholm operator](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-transforms-and-fredholm-comparisons/closed-operator-graph-fredholm-realization.md)

## Proof depends on

- [An arbitrary graph-algebra idempotent has the unbounded phase-compression index](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-transforms-and-fredholm-comparisons/idempotent-phase-graph-index-comparison.md)
- [The bounded even residue index pairing](invertible-even-bounded-residue-index.md)
- [Finite matrix amplification of spectral residue data](../differential-calculus/spectral-data-matrix-amplification.md)

## Expansion

- Retain the normalized scalar/diagonal Hochschild b,B and finite idempotent evaluation model obligations.
- Compare the bounded idempotent pairing and same-range graph-domain operator index in those held models. The cyclic evaluation remains in its original algebra or forced unitization.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Theorem2.27(b), Example2.28 and Theorem7.12, pp.82–83,115–116; the original idempotent graph-domain interpretation uses the explicit same-range route.
