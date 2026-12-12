# The generator of periodic translations on the circle

On complex $L^2((0,2\pi),dx)$, let $U(t)f(x)=f(x-t\bmod 2\pi)$. In the convention $U(t)=e^{-itA}$ the generator is

$$Af=-i f',\qquad D(A)=\{f:\ f\text{ has an absolutely continuous representative on }[0,2\pi],\ f'\in L^2,\ f(0)=f(2\pi)\}.$$

The endpoint values refer to that representative. The matching condition does not require them to vanish. In particular $A e^{inx}=n e^{inx}$ for every integer $n$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the group acts on equivalence classes: periodic translation preserves Lebesgue measure.
- [Infinitesimal generator of a one-parameter unitary group](generator-of-a-one-parameter-unitary-group.md): the Hamiltonian generator multiplies the two-sided $L^2$ difference-quotient limit by $i$.
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): absolute continuity is imposed on a full closed period.

## Proof depends on

- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): write $c_n(f)=(2\pi)^{-1}\int_0^{2\pi}e^{-inx}f(x)\,dx$. Changing variables on a period gives $c_n(U(t)f)=e^{-int}c_n(f)$. Translation is unitary with inverse $U(-t)$, and Parseval gives strong continuity since $|e^{-int}-1|^2|c_n(f)|^2\le4|c_n(f)|^2$ and each term tends to zero.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): for an absolutely continuous periodic representative, apply the fundamental theorem to the real and imaginary parts of $e^{-inx}f(x)$. The boundary term is zero, so $c_n(f^\prime)=in c_n(f)$, including $c_0(f^\prime)=0$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): if $f^\prime\in L^2$ as well, the quotient coefficients $h^{-1}(e^{-inh}-1)c_n(f)$ tend to $-in c_n(f)$. The squared coefficient errors are at most $4n^2|c_n(f)|^2=4|c_n(f^\prime)|^2$, summable by Parseval. Counting-measure dominated convergence thus gives norm convergence to $-f^\prime$, and the generator acts as stated.
- [Carathéodory solutions of linear systems with locally integrable inputs](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md): conversely, suppose the quotients converge in $L^2$ to $v$. Each Fourier coefficient is a bounded functional, so $c_n(v)=-in c_n(f)$ and $c_0(v)=0$. On this finite interval $v\in L^1$. Integrating $-v$ gives an absolutely continuous primitive $F$ with derivative $-v$ almost everywhere (the zero-matrix system, componentwise); its endpoint values agree since $c_0(v)=0$. Adjust the additive constant so $c_0(F)=c_0(f)$. The preceding integration by parts gives $in c_n(F)=-c_n(v)=in c_n(f)$ for all nonzero $n$. Parseval identifies $F=f$ almost everywhere, giving the required representative.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), AMS Graduate Studies in Mathematics 157 (2014), §5.1. Identifying the generator is posed as an exercise in Problem 5.1, printed p. 148. See (5.2) and Theorem 5.1(ii), pp. 145–146, for the sign of the derivative; §2.2, (2.36)–(2.38), p. 70, for the periodic momentum domain; and §1.7, Problem 1.21, p. 60, for the periodic exponential basis.
