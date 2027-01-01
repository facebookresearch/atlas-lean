# Weighted quadratic form of a real interval multiplier

**Lemma (Teschl, §2.3, §2.4, and §6.5).** Let $q:(0,1)\to\mathbb R$ be measurable. Multiplication by $q$ on its maximal domain $D(M_q)=\{u\in L^2(0,1):qu\in L^2(0,1)\}$ is self-adjoint. Its spectral form domain is

$$Q(M_q)=D(|M_q|^{1/2})=\{u\in L^2(0,1):\sqrt{|q|}\,u\in L^2(0,1)\}=\left\{u\in L^2(0,1):\int_0^1 |q(x)|\,|u(x)|^2\,dx<\infty\right\}.$$

For $u\in Q(M_q)$ its spectral quadratic form is

$$\mathfrak q_q(u)=\int_0^1 q(x)|u(x)|^2\,dx.$$

For the maximal multiplier in (2.74), real-valuedness gives symmetry. Multiplication by $1/(q\mp i)$ maps $L^2(0,1)$ into $D(M_q)$ because both $1/(q\mp i)$ and $q/(q\mp i)$ are bounded. Hence both $M_q-i$ and $M_q+i$ are onto, giving self-adjointness.

In the spectral calculus for multiplication operators, $|M_q|^{1/2}$ multiplies by $\sqrt{|q|}$, as in the opening example of §6.5, and $\operatorname{sgn}(M_q)$ multiplies by the pointwise sign of $q$. The domain criterion follows by squaring the $L^2$ norm of $\sqrt{|q|}\,u$. The square-root and sign factors in (6.46) give the spectral form value $\langle \sqrt{|q|}\,u,\operatorname{sgn}(q)\sqrt{|q|}\,u\rangle_{L^2}$, which is the stated integral. The domain criterion ensures absolute convergence, even when $q$ is not bounded below. For $q\ge 0$ this reduces to (2.50)–(2.51).

## Depends on

- [Dirichlet operator and potential domains on the unit interval](dirichlet-operator-and-potential-domains.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=89), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, p. 77, nonnegative multiplication example, (2.50)–(2.51); §2.4, p. 83, maximal multiplication domain, (2.74); §6.5, p. 174, opening example, square-root multiplier domain on the unit interval, and p. 177, square-root and sign factorization, (6.46).
