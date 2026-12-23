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
- [The unitary exponential of a self-adjoint operator](../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [Continuous integral representation of CFC coefficients](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/normal-operator-coefficient-measures/normal-cfccoefficient-measure-represents.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Fourier coefficients of a measure on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md)
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)

## Expansion

A good expansion links:

- a page showing that the spectral law at $f$ of any self-adjoint $A$ with $e^{-iA}=U$ wraps onto $\mu_f$ on the circle, by comparing [Fourier coefficients of measures on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md), through the [measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md);
- a page for the lower bound $V_A(f)\ge\min_c\int d(\theta,c)^2\,d\mu_f$, with variance as the squared centered norm (Teschl, §2.1, (2.5)–(2.6), for expectation and variance);
- a page showing that the lifted logarithm $B_c=L_c(U)$ is a bounded generator attaining the bound at a minimizing center, with no atom of $\mu_f$ at the cut and lifted mean $c$;
- a page for the description of all minimizing generators through the cyclic space $C_f$ and its complement;
- a page for the variance range of a fixed generator and the first minimax value $\pi^2$, attained exactly by the bounded generators of spectral diameter $2\pi$;
- a page for the average of the centered angle variance over centers, which gives $v(f)\le\pi^2/3$, using [Fubini's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md);
- a page for the Fourier-coefficient bound on $|\widehat\mu_f(k)|$ in terms of the deficit $\pi^2/3-v(f)$;
- a page identifying the states with $v(f)=\pi^2/3$ as those with $\{U^jf\}$ orthonormal, with an example where none exists;
- a page for the criterion for sequences approaching $\pi^2/3$, by weak convergence to the uniform measure, using [Fejér's theorem](../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), §2.1, (2.5)–(2.6), printed p. 64, for expectation and the squared centered-norm convention for variance; §5.1, Theorem 5.1(i), printed pp. 145–146, for the sign convention $e^{-itA}$ of the unitary group generated by a self-adjoint operator.

The main result is derived here.
