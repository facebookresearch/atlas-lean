# The even residue pairing computes the literal projection-domain index

For even invertible residue data with separable H, choose even n≥2 with n>d+1 and a projection $e=e^*=e^2\in M_r(A)$, r≥1. Write D_r for the matrix amplification and H_±^r for its graded summands. Then

$$P_\Phi(e)=\operatorname{ind}\bigl(D_{e,+}:e(\operatorname{Dom}(D_r)\cap H_+^r)\to eH_-^r, x\mapsto eD_rx\bigr).$$

This is the graph-domain Fredholm index with kernel-minus-cokernel convention.

## Proof sketch

The bounded even residue pairing gives the index of e sign(D_r)_+ e with its normalized e−I_r/2 initial correction. The spectral-triple commutator hypothesis gives domain preservation and bounded [D_r,e], and e is even. Apply the orthogonal phase-compression comparison to the amplified operator. The resulting unbounded domain is exactly the displayed image of the original graded domain; no residue calculus for the compressed operator is presumed.

## Depends on

- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [The graph-Hilbert realization of a closed Fredholm operator](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-transforms-and-fredholm-comparisons/closed-operator-graph-fredholm-realization.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)
- [The finite normalized even periodic pairing](../../../cyclic-cohomology/normalized-periodic-pairings/normalized-even-periodic-pairing.md)
- [The spectral residue cochain](../residue-cocycles/spectral-residue-cocycle.md)

## Proof depends on

- [The bounded even residue index pairing](invertible-even-bounded-residue-index.md)
- [An orthogonal phase compression has the unbounded graph-domain index](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-transforms-and-fredholm-comparisons/orthogonal-phase-compression-index-comparison.md)
- [Finite matrix amplification of spectral residue data](../differential-calculus/spectral-data-matrix-amplification.md)
- [Unital spectral triples](../../summability-and-index-pairings/spectral-triple.md)

## Expansion

- Retain and construct the normalized scalar/diagonal Hochschild b,B and finite evaluation comparisons from the existing held coefficient model.
- Compare the specified periodic idempotent evaluation with the bounded index and the literal graph-domain projection index; no normalized B pullback along a nonunital coefficient inclusion is used.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Theorem6.1, Theorem7.12 and Example2.28, pp.82–83,106,115–116; projection-domain interpretation uses the stated graph/phase comparison.
- Ezra Getzler and András Szenes, On the Chern character of a theta-summable Fredholm module, Journal of Functional Analysis84(2)(1989),343–357, DOI10.1016/0022-1236(89)90102-x — [source edition](https://sites.northwestern.edu/getzler/files/2019/08/char.pdf), Section3 projection block reduction, author p.11.
