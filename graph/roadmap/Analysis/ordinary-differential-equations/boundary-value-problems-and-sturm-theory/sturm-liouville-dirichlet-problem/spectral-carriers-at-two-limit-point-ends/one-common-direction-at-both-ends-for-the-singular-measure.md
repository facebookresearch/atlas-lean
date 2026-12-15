# One common direction at both ends for the singular measure

On $I=(a,b)$ consider $\tau u=r^{-1}(-(pu')'+qu)$ with real locally integrable $1/p,q,r$ and $p,r>0$ almost everywhere. Take both endpoints limit point, so the self-adjoint realization $A$ in $L^2(I,r\,dx)$ requires no endpoint conditions. Fix $c\in I$ and use solutions with $u$ and $pu'$ locally absolutely continuous. For $e=a$ or $b$, compare solutions at real energy $E$ by their $L^2(r\,dx)$ norms between $c$ and $x$ as $x\to e$ from within $I$. A nonzero solution is sequentially subordinate at $e$ if the lower limit of its norm divided by the norm of some linearly independent solution at the same energy is zero. Let $\mu$ be the trace measure of the two-component spectral representation based at $c$; thus the matrix measure is $R\,d\mu$ with $R\ge0$ and $\operatorname{tr}R=1$ almost everywhere for $\mu$. For $0\le\alpha<\pi$ let $s_\alpha(E,\cdot)$ solve $\tau s=Es$ with $(s(c),(ps')(c))=(\sin\alpha,\cos\alpha)$. Write $S_{e,\alpha}$ for the energies where this solution is sequentially subordinate at $e$. The singular part $\mu_{\rm s}$ relative to Lebesgue measure is carried by

$$S=\bigcup_{0\le\alpha<\pi}\bigl(S_{a,\alpha}\cap S_{b,\alpha}\bigr),\qquad \mu_{\rm s}(\mathbb R\setminus S)=0.$$

The angle may depend on the energy, but must select the **same** initial-data line for both ends. The conclusion is a carrier statement, not equality with a closed spectral set or an assertion that every point of $S$ is an eigenvalue.

## Depends on

- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Lebesgue decomposition theorem](../../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)

## Proof depends on

- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): the trace measure detects the spectral projections in the two-component representation. Teschl compares the singular trace carrier to the simultaneous endpoint test; concentration on a carrier is an almost-everywhere statement about that measure.

## Expansion

Attach the trace boundary carrier (9.112)–(9.113), the diagonal Weyl-matrix entries (9.103), and the matching of a common projective boundary value of the endpoint coefficients with the subordinate initial-data line (Lemma 9.24 and the proof of (9.116), pp. 243, 248–249).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=260), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.6, Theorem 9.31, (9.116), p. 248, and the matching of the endpoint coefficients in the proof on p. 249. The angle convention is (9.45), p. 234, reapplied at the interior normalization (9.97), p. 245; (9.92), (9.95), p. 243, define the one-sided tests.
