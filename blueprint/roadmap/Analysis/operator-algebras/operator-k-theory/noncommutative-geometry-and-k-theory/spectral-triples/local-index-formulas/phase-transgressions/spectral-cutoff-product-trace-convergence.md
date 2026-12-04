# Trace-norm convergence of internal spectral cutoffs

Let a finite product of smooth-core operators have full-scale orders $m_1,\ldots,m_k$ with $\sum m_j\le-r$ for $r>d$. For $P_M=\mathbf1_{[-M,M]}(D)$, insert P_M at every end and between every adjacent factor. The resulting finite-rank products converge to the original bounded product in trace norm. The error is bounded by $\|(1-P_M)\Lambda^{-r}\|_{S_1}$ times a finite sum of products of the full-scale operator norms; hence convergence is uniform for uniformly bounded order profiles and partial-product norms.

## Proof sketch

Telescope the inserted cutoffs. Each error is $L(1-P_M)R$, with partial orders m_L,m_R and sum at most −r. Set $B_L=L\Lambda^{-m_L}$ and $B_R=\Lambda^{-m_R}R$, which are bounded by the full-scale estimates. The error is $B_L(1-P_M)\Lambda^{m_L+m_R}B_R$. Its trace norm is controlled by the Schatten tail and the remaining bounded nonpositive power. This tail tends to zero because Lambda^−r is trace class. Spectral windows are finite rank. The proof does not treat compression of the coefficient algebra as a homomorphism.

## Depends on

- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [Analytic order on all real spectral levels](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/full-spectral-analytic-order.md)

## Proof depends on

- [Composition of full-scale analytic orders](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/full-scale-order-composition.md)
- [Schatten factorization of a positive smoothing bound](../phase-calculus/positive-scale-schatten-factorization.md)
- [Finite spectral windows for a compact-resolvent operator](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/compact-resolvents/compact-resolvent-spectral-windows.md)
- [Hölder multiplication for Schatten operators](../../../../../../operator-theory/spectral-theory/schatten-holder-inequality.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Finite-analytic-dimension and trace-class argument, Definition4.8 and Proposition4.14, pp.94–99; finite spectral cutoffs give the explicit trace-norm version.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics, Graduate Studies in Mathematics 99, AMS, 2009, checked author edition — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Compact spectral windows and trace ideals, Theorem6.6 and section6.3, pp.136,139–144.
