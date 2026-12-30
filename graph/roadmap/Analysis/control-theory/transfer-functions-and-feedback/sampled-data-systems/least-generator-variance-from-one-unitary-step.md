# Least generator variance from one unitary step

Only the time-one transition $U$ of a unitary evolution on a nonzero complex Hilbert space is known. Its compatible generators are **all** self-adjoint $A$ with $e^{-iA}=U$, not just scalar choices of a logarithm on the spectrum. For a unit vector $f$ set $V_A(f)=\|(A-\langle f,Af\rangle)f\|^2$ when $f\in D(A)$ and $V_A(f)=+\infty$ otherwise (inner product linear in the second slot). Write $\mu_f$ for the spectral probability of $U$ at $f$ in the angle convention $U=e^{-i\theta}$: $\mu_f(B)=\|E_U(B)f\|^2$ for Borel sets $B\subseteq\mathbb R/2\pi\mathbb Z$, where $E_U$ is the projection-valued measure of $U$ carried to angles by $\theta\mapsto e^{-i\theta}$. Write $d(\theta,c)=\min_{k\in\mathbb Z}|\theta-c+2\pi k|$. Then

$$v(f):=\min_{e^{-iA}=U} V_A(f)=\min_{c\bmod 2\pi}\int d(\theta,c)^2\,d\mu_f(\theta).$$

The minimum is attained by a bounded logarithm. For any minimizing center choose a real representative $c$ and lift the angles into $[c-\pi,c+\pi)$: let $L_c(\theta)$ be the representative of $\theta$ in $[c-\pi,c+\pi)$, and call the resulting bounded generator $B_c=L_c(U)$. The measure has no atom at the cut $c+\pi\bmod 2\pi$, and the mean $\int L_c\,d\mu_f$ of the lifted angles is $c$. All minimizing generators are precisely $B_c$ on the cyclic space $C_f=\overline{\operatorname{span}}\{U^j f:j\in\mathbb Z\}$ and an arbitrary self-adjoint logarithm of $U|_{C_f^\perp}$ on the complement, for some minimizing real representative $c$. An atom elsewhere in the spectrum at the cut, invisible to $f$, does not constrain that complement.

If $\sigma(U)$ is the whole unit circle, the two orders of choosing a state and a compatible generator give different values:

$$\min_{e^{-iA}=U}\ \sup_{\|f\|=1} V_A(f)=\pi^2,\qquad \sup_{\|f\|=1}\ \min_{e^{-iA}=U} V_A(f)=\pi^2/3.$$

The first minimum is attained exactly by the bounded compatible generators $A$ of spectral diameter $\max\sigma(A)-\min\sigma(A)=2\pi$. The second supremum is attained exactly by the unit vectors whose spectral probability $\mu_f$ is the uniform angle measure $d\theta/(2\pi)$, equivalently those with $\{U^j f:j\in\mathbb Z\}$ orthonormal. It need not be attained. A sequence of unit states approaches the second value exactly when its spectral probabilities converge weakly to $d\theta/(2\pi)$, that is, their integrals of every continuous function on the circle converge to its integral against $d\theta/(2\pi)$. More quantitatively, with $\widehat\mu_f(k)=\int e^{-ik\theta}d\mu_f(\theta)$, for every $k\ne0$ one has

$$ |\widehat\mu_f(k)|\le\tfrac12 k^2\big(\pi^2/3-v(f)\big).$$

## Depends on

- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the exponential $e^{-iA}$ and the domain $D(A)$ of a self-adjoint operator on an arbitrary Hilbert space.

## Proof depends on

- [The spectral law at a unit vector of any self-adjoint logarithm of a unitary wraps onto the angle law of the unitary](wrapping-the-spectral-law-of-a-unitary-logarithm.md)
- [Every self-adjoint logarithm of a unitary has variance at a unit vector at least the least mean squared circular distance of the angle law](lower-bound-for-the-variance-of-a-unitary-logarithm.md)
- [At a minimizing center $c$, the logarithm of a unitary with angles lifted into $[c-\pi,c+\pi)$ attains the least variance, with no angle mass at the cut and lifted mean $c$](lifted-logarithm-attains-the-least-variance.md)
- [The self-adjoint logarithms of a unitary with least variance at a unit vector are a lifted logarithm on the cyclic space of the vector and any logarithm on its complement](all-least-variance-logarithms-of-a-unitary.md)
- [Variance range of a self-adjoint operator, and the value $\pi^2$ of the least worst-case variance among logarithms of a unitary with full spectrum](variance-range-and-minimax-for-unitary-logarithms.md)
- [Averaging the mean squared circular distance of a probability measure on the circle over all centers gives $\pi^2/3$](average-circular-variance-over-centers.md)
- [The Fourier coefficients of a probability measure on the circle are bounded by its deficit of least mean squared circular distance below $\pi^2/3$](fourier-coefficients-bounded-by-the-circular-variance-deficit.md)
- [A unit vector has least angle variance $\pi^2/3$ for a unitary exactly when its orbit under the unitary is orthonormal, and such vectors need not exist when the spectrum is the whole circle](unit-vectors-of-largest-least-angle-variance.md)
- [Probability measures on the circle approach least mean squared circular distance $\pi^2/3$ exactly when they converge weakly to the uniform measure](sequences-approaching-the-largest-least-angle-variance.md)
- [Continuous integral representation of CFC coefficients](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/normal-operator-coefficient-measures/normal-cfccoefficient-measure-represents.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Fourier coefficients of a measure on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md)
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)

## Expansion

- Settle the nine lemma pages linked first under `## Proof depends on`; they are own results whose derivations are given with the change that adds them.
- Check the variance convention against [Teschl, *Mathematical Methods in Quantum Mechanics*][teschl2014mathematical], §2.1, (2.5)–(2.6), printed p. 64, and the sign convention $e^{-itA}$ against §5.1, Theorem 5.1(i), printed pp. 145–146.

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), §2.1, (2.5)–(2.6), printed p. 64, for expectation and the squared centered-norm convention for variance; §5.1, Theorem 5.1(i), printed pp. 145–146, for the sign convention $e^{-itA}$ of the unitary group generated by a self-adjoint operator.

The main result is derived here.
