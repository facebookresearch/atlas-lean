# The analytic KK class of the canonical kernel repair

Let the represented norm closure $B$ be separable and let $H$ be separable, with the noninvertible residue hypotheses above. Restrict the repaired representation to the original coefficients, $\rho(b)=\operatorname{diag}(b,0)$. The involutive bounded representative $F_K=D_K|D_K|^{-1}$ defines the same class as $D(1+D^2)^{-1/2}$ in $KK_0(B,\mathbb C)$ for even data, and in $KK_1(B,\mathbb C)$ for odd data. The odd statement uses the existing positive complex Clifford generator with square one; no coefficient grading is forgotten.

## Proof sketch

The initial two-copy bounded cycle is the direct sum of the original bounded-transform cycle and a zero-representation degenerate cycle. The finite-kernel formula makes the repaired bounded transform a compact perturbation on this same countably generated module. Both operators are self-adjoint and odd after the stated grading/Clifford conversion. Their graded anticommutator is positive modulo compacts, since the correction is compact, so the existing operator-homotopy theorem identifies their KK classes. Finally choose $\varepsilon>0$ below the gap of $D_K$. The function $\operatorname{sgn}(x)-f(x)$ on $|x|\ge\varepsilon$ extends continuously across the gap by the odd linear interpolation $x(1-f(\varepsilon))/\varepsilon$. This extension vanishes at infinity and agrees on the spectrum, so the compact-resolvent C-zero calculus proves $F_K-f(D_K)$ compact. The same compact-perturbation argument identifies these endpoints. This is a bounded-cycle proof with the required separability and coefficient grading.

## Depends on

- [Residue data with a canonical finite kernel](noninvertible-residue-datum.md)
- [The canonical two-copy kernel operator](canonical-kernel-operator.md)
- [The forced unitized two-copy representation](unitized-two-copy-representation.md)
- [Analytic K-homology](../../../kk-theory/k-homology-and-exact-triangles/analytic-k-homology.md)
- [Graded Kasparov cycles](../../../kk-theory/cycles-and-pictures/kasparov-cycle.md)
- [Complex graded Clifford algebras](../../../../real-and-graded-k-theory/complex-graded-clifford-algebras.md)

## Proof depends on

- [The finite-rank bounded-transform path](kernel-bounded-transform-path.md)
- [Compactness of a vanishing-at-infinity spectral function](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/compact-resolvents/compact-resolvent-c0-calculus.md)
- [Self-adjointness and invertibility of the canonical repair](kernel-operator-invertibility-and-grading.md)
- [The analytic K-homology class of a spectral triple](../../summability-and-index-pairings/spectral-triple-analytic-k-homology.md)
- [Positive anticommutators give operator homotopies](../../../kk-theory/kasparov-products/kk-positive-anticommutator-homotopy.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Canonical repair, section 6.1, pp.106–107; analytic comparison uses the explicit finite-rank path.
- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Definitions 17.2.1–17.2.4, Proposition 17.2.5 and positive-anticommutator Proposition 17.2.7, pp.147–149; bounded transform, section 17.11.
