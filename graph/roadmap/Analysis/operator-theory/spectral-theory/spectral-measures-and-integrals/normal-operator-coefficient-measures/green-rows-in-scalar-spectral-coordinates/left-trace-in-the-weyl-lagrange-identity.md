# Left boundary term in the Lagrange identity for Weyl solutions

Let $A$ be the separated self-adjoint Sturm–Liouville realization on $(a,b)$ with regular left endpoint and weight $r\,dx$. Use the normalized right solution $u_b(z)=c(z)+m_b(z)s(z)$. The left traces of $s$ and $c$, in the order value and quasi-derivative $f^{[1]}=pf'$, are $(\sin\alpha,\cos\alpha)$ and $(\cos\alpha,-\sin\alpha)$ for a fixed real $\alpha$. Write $W_x(f,g)=f(x)g^{[1]}(x)-f^{[1]}(x)g(x)$, with no complex conjugation.

For all $z,w$ in the resolvent set $\rho(A)$ and $a<x<b$,

$$
(z-w)\int_a^x u_b(z,y)u_b(w,y)r(y)\,dy
=W_x(u_b(z),u_b(w))+m_b(z)-m_b(w).
$$

## Depends on

- [Regular left basis and normalized right solution](regular-left-basis-and-normalized-right-solution.md)
- [Spectrum and resolvent set of a self-adjoint operator](../../../spectrum-of-self-adjoint-operators/the-spectrum-from-projections-of-open-intervals.md)
- [Maximal domain and endpoint Wronskians](../../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/minimal-and-maximal-sturm-liouville-domains/separate-endpoint-tests-for-the-minimal-operator-domain.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Absolutely continuous function on an interval](../../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS GSM 157 (2014), §9.1, (9.4)–(9.5), p. 218, and the regular endpoint observation after Theorem 9.1, p. 219; §9.3, (9.44)–(9.45), p. 234, and (9.51)–(9.54), p. 235; proof of Lemma 9.14 across pp. 235–236 (the two identities up to an interior point).
