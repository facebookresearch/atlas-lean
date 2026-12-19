# The generator of periodic translations on the circle

On complex $L^2((0,2\pi),dx)$, let $U(t)f(x)=f(x-t\bmod 2\pi)$. In the convention $U(t)=e^{-itA}$ the generator is

$$Af=-i f',\qquad D(A)=\{f:\ f\text{ has an absolutely continuous representative on }[0,2\pi],\ f'\in L^2,\ f(0)=f(2\pi)\}.$$

The endpoint values refer to that representative. The matching condition does not require them to vanish. In particular $A e^{inx}=n e^{inx}$ for every integer $n$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the Hilbert space is $L^2$ of Lebesgue measure on $(0,2\pi)$, whose elements are equivalence classes of functions.
- [Infinitesimal generator of a one-parameter unitary group](generator-of-a-one-parameter-unitary-group.md): the Hamiltonian generator multiplies the two-sided $L^2$ difference-quotient limit by $i$.
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): absolute continuity is imposed on a full closed period.

## Proof depends on

- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): Fourier coefficients and Parseval's identity.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integration by parts for absolutely continuous functions.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): dominated convergence for series.
- [Carathéodory solutions of linear systems with locally integrable inputs](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md): the indefinite integral of an integrable function.

## Expansion

A good expansion links:

- strong continuity and unitarity of the periodic translation group on $L^2((0,2\pi),dx)$;
- the Fourier coefficients of a translate, $c_n(U(t)f)=e^{-int}c_n(f)$;
- the Fourier coefficients of the derivative of an absolutely continuous $g$ on $[0,2\pi]$, $c_n(g')=in\,c_n(g)+(g(2\pi)-g(0))/(2\pi)$;
- absolute continuity of the indefinite integral of an integrable function, with that function as its derivative almost everywhere.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), AMS Graduate Studies in Mathematics 157 (2014), §5.1, Problem 5.1, printed p. 148, for the periodic translation group on $L^2(0,2\pi)$, which the book poses as an exercise; (5.2) and Theorem 5.1(ii), pp. 145–146, for the sign convention $U(t)=e^{-itA}$. The main result is derived here.
