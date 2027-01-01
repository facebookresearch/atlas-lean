# Either-end test for the absolutely continuous spectrum

On $I=(a,b)$ consider $\tau u=r^{-1}(-(pu')'+qu)$ with real locally integrable $1/p,q,r$ and $p,r>0$ almost everywhere. Take both endpoints limit point, so the self-adjoint realization $A$ in $L^2(I,r\,dx)$ requires no endpoint conditions. Fix $c\in I$ and use solutions with $u$ and $pu'$ locally absolutely continuous. For $e=a$ or $b$, compare solutions at real energy $E$ by their $L^2(r\,dx)$ norms between $c$ and $x$ as $x\to e$ from within $I$. A nonzero solution is sequentially subordinate at $e$ if the lower limit of its norm divided by the norm of some linearly independent solution at the same energy is zero. Let $\mu$ be the trace measure of the two-component spectral representation based at $c$; thus the matrix measure is $R\,d\mu$ with $R\ge0$ and $\operatorname{tr}R=1$ almost everywhere for $\mu$. Let $N_e$ consist of energies at which there is **no** subordinate solution at $e$. Then $N=N_a\cup N_b$ carries the absolutely continuous part $\mu_{\rm ac}$ relative to Lebesgue measure: $\mu_{\rm ac}(\mathbb R\setminus N)=0$. This carrier is minimal in the measure sense: any measurable subset of $N$ of zero $\mu_{\rm ac}$ measure has zero Lebesgue measure. The spectrum of the restriction to the absolutely continuous subspace is

$$\sigma_{\rm ac}(A)=\{E:\ |N\cap(E-\varepsilon,E+\varepsilon)|>0\text{ for every }\varepsilon>0\},$$

where $|\cdot|$ is Lebesgue measure. Either endpoint suffices for membership in $N$; the displayed closed set is its essential closure.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Lebesgue decomposition theorem](../../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): the specific representation needed here is the matrix multiplication model with trace measure $\mu$, not just existence of a scalar multiplication model. Once the minimal carrier is identified, an open interval has positive $\mu_{\rm ac}$ mass exactly when its intersection with the carrier has positive length. This gives the essential closure.

## Expansion

Attach the two-ended Weyl matrix and trace-measure identities (9.103), (9.107) and (9.112), the endpoint tests in Corollary 9.25, and the boundary-value results of Theorem 3.27 and Corollary 3.29 used to identify the minimal carrier in the proof of Theorem 9.31.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=260), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.6, Theorem 9.31, (9.112)–(9.115) and proof, pp. 248–249; normalization of the two-component spectral measure (9.97)–(9.100), p. 245, and the opposite endpoint signs (9.102)–(9.104), p. 246. See §9.5, (9.89), (9.92), (9.94), pp. 242–243; essential closure (3.82), p. 116, and minimal supports, p. 338.
