# The canonical repaired residue pairing has the original projection-domain index

For canonical even noninvertible residue data with separable H, choose even n≥2 with n>d+1 and $e=e^*=e^2\in M_r(A)$, r≥1. Evaluate the repaired residue on the forced unitization U at $\iota(e)=(0,e)$. Then

$$P_{\Phi^K}(\iota(e))=\operatorname{ind}\bigl(D_{e,+}:e(\operatorname{Dom}(D_r)\cap H_+^r)\to eH_-^r, x\mapsto eD_rx\bigr).$$

The left side uses the actual unit of U; the right side uses the original operator D and its literal projection domain.

## Proof sketch

The unitized bounded pairing gives the index of ρ_r(e)F_Kρ_r(e), where ρ_r(e)=diag(e,0) and the repaired grading is diag(Γ_r,−Γ_r). Amplify the repaired datum and use the finite unitary reindexing $(H\oplus_2H)^r\cong H^r\oplus_2H^r$ of Hilbert direct sums with their l2 norms. This is an even orthogonal projection preserving the repaired domain, with bounded repaired commutator. Apply the phase-compression comparison to invertible D_K. Its domain is Dom(D_r)⊕Dom(D_r), and its compression by diag(e,0) has domain $eDom(D_r)⊕\{0\}$ and value (eD_rx,0); both finite-kernel off-diagonal blocks disappear. The graph and graded target therefore identify with those on the right side. The cyclic evaluation stays on U throughout.

## Depends on

- [Residue data with a canonical finite kernel](../kernel-repair/noninvertible-residue-datum.md)
- [The forced unitized two-copy representation](../kernel-repair/unitized-two-copy-representation.md)
- [The graph-Hilbert realization of a closed Fredholm operator](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-transforms-and-fredholm-comparisons/closed-operator-graph-fredholm-realization.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)
- [The finite normalized even periodic pairing](../../../cyclic-cohomology/normalized-periodic-pairings/normalized-even-periodic-pairing.md)
- [The spectral residue cochain](../residue-cocycles/spectral-residue-cocycle.md)
- [The repaired calculus preserves analytic dimension and poles](../kernel-repair/repaired-calculus-admissibility.md)

## Proof depends on

- [The bounded even residue index after canonical kernel repair](canonical-kernel-even-bounded-residue-index.md)
- [An orthogonal phase compression has the unbounded graph-domain index](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-transforms-and-fredholm-comparisons/orthogonal-phase-compression-index-comparison.md)
- [The canonical two-copy kernel operator](../kernel-repair/canonical-kernel-operator.md)
- [Self-adjointness and invertibility of the canonical repair](../kernel-repair/kernel-operator-invertibility-and-grading.md)
- [The bounded commutator of the repaired representation](../kernel-repair/kernel-representation-commutator.md)
- [Finite matrix amplification of spectral residue data](../differential-calculus/spectral-data-matrix-amplification.md)

## Expansion

- Retain and construct the normalized scalar/diagonal Hochschild b,B and finite evaluation comparisons from the existing held coefficient model.
- Compare the specified periodic idempotent evaluation with the bounded index and the literal graph-domain projection index; no normalized B pullback along a nonunital coefficient inclusion is used.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition6.4, Examples6.5–6.6 and Theorem7.13, pp.107–108,116; the original-domain compression is the displayed block deduction.
