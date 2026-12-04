# The canonical repaired residue has its repaired Fredholm representative

For canonical even noninvertible residue data with separable H, fix even n≥2 with n>d+1 and form the forced unitization U, D_K and its admissible repaired calculus. The repaired residue cocycle Phi^K and the normalized character of F_K, restricted from its external-unitization model to U, differ by a finite (b+B) coboundary on U. The cobounding tuple and both cocycles restrict to zero along the unital scalar map $\sigma:\mathbb C\to U$, $\lambda\mapsto(\lambda,0)$. This gives their scalar-relative comparison on the forced unitization. If the original norm closure B is separable, the separate original-coefficient operator restriction of F_K is its canonical analytic KK representative. No normalized B-chain pullback along the nonunital coefficient inclusion $A\to U$, $a\mapsto(0,a)$, is asserted.

## Proof sketch

The kernel packet gives actual invertible, regular and finitely summable represented data with the same dimension and continuation bounds; apply the even phase/residue comparison to these data on U. In positive degrees all scalar tuples have zero Dirac commutators. In degree zero the two grading-weighted blocks with the same repaired Laplacian cancel. Both transgressions are scalar-zero: the finite residue tuple contains noninitial commutators, and the phase tuple is B of an insertion cochain whose scalar commutators vanish. Thus the finite cobounding tuple stays in the scalar-restriction kernel. The canonical bounded-cycle KK theorem uses the nonunital original-coefficient representation, a distinct valid operator restriction; it is not used to manufacture a normalized cyclic pullback.

## Depends on

- [Residue data with a canonical finite kernel](../kernel-repair/noninvertible-residue-datum.md)
- [The forced unitized two-copy representation](../kernel-repair/unitized-two-copy-representation.md)
- [The canonical two-copy kernel operator](../kernel-repair/canonical-kernel-operator.md)
- [The repaired calculus preserves analytic dimension and poles](../kernel-repair/repaired-calculus-admissibility.md)
- [The even residue class has the normalized Fredholm representative](even-residue-fredholm-character-comparison.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [Regularity and finite summability after canonical repair](../kernel-repair/kernel-repair-regularity-and-summability.md)
- [The analytic KK class of the canonical kernel repair](../kernel-repair/kernel-repair-kk-comparison.md)

## Expansion

- Construct the normalized scalar b,B maps and their tensor/coefficient comparisons in the actual held Hochschild model.
- Compare the phase-context graded cyclic/product/Dirac calculations with these cochains. Compression of A is not a homomorphism; any finite-window product errors must be controlled by the stated trace-cutoff lemma.
- Compare the analytic parameter derivative with the cochain maps and the local gamma-pole continuation.
- Construct the scalar restriction chain map on U and its zero-scalar subcomplex. The original coefficient inclusion is nonunital and must not be treated as a normalized B-chain map.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition6.4 and Theorem7.13 canonical repaired character comparison, pp.107–108,116.
- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Section2.7, Definition2.32 and Remark2.33, pp.84–85; the scalar-relative nonunital convention.
