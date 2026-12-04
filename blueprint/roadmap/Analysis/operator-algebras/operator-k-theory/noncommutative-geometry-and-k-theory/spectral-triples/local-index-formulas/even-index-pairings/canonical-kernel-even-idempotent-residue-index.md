# The canonical repaired residue pairing has the original arbitrary-idempotent graph index

For canonical even noninvertible residue data with separable H, choose even n≥2 with n>d+1 and any idempotent e∈M_r(A), r≥1. On the forced unitization U,

$$P_{\Phi^K}(\iota(e))=\operatorname{ind}\bigl(D_{e,+}:e(\operatorname{Dom}(D_r)\cap H_+^r)\to eH_-^r, x\mapsto eD_rx\bigr).$$

The right side uses the original D and the graph-domain index; the left side stays on U at iota(e)=(0,e), with U's unit.

## Proof sketch

The unitized bounded residue pairing gives the compression index of the even idempotent E=diag(e,0) for invertible D_K. After Hilbert l2 copy reindexing, E preserves the repaired domain and has bounded commutator. The general idempotent phase/graph theorem applies. Compressing D_K by E kills both off-diagonal kernel blocks and gives exactly (eD_rx,0) on $eDom(D_r)⊕\{0\}$, with the original graded summands. The resulting graph realization is the right-hand operator. No normalized B-chain pullback to A, nor evaluation at an auxiliary projection outside A, is used.

## Depends on

- [Residue data with a canonical finite kernel](../kernel-repair/noninvertible-residue-datum.md)
- [The forced unitized two-copy representation](../kernel-repair/unitized-two-copy-representation.md)
- [The spectral residue cochain](../residue-cocycles/spectral-residue-cocycle.md)
- [The finite normalized even periodic pairing](../../../cyclic-cohomology/normalized-periodic-pairings/normalized-even-periodic-pairing.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The graph-Hilbert realization of a closed Fredholm operator](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-transforms-and-fredholm-comparisons/closed-operator-graph-fredholm-realization.md)

## Proof depends on

- [An arbitrary graph-algebra idempotent has the unbounded phase-compression index](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-transforms-and-fredholm-comparisons/idempotent-phase-graph-index-comparison.md)
- [The bounded even residue index after canonical kernel repair](canonical-kernel-even-bounded-residue-index.md)
- [The canonical two-copy kernel operator](../kernel-repair/canonical-kernel-operator.md)
- [Self-adjointness and invertibility of the canonical repair](../kernel-repair/kernel-operator-invertibility-and-grading.md)
- [The bounded commutator of the repaired representation](../kernel-repair/kernel-representation-commutator.md)

## Expansion

- Retain the normalized scalar/diagonal Hochschild b,B and finite idempotent evaluation model obligations.
- Compare the bounded idempotent pairing and same-range graph-domain operator index in those held models. The cyclic evaluation remains in its original algebra or forced unitization.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition6.4, Examples6.5–6.6 and Theorem7.13, pp.107–108,116; the graph-domain interpretation is the same-range block deduction.
