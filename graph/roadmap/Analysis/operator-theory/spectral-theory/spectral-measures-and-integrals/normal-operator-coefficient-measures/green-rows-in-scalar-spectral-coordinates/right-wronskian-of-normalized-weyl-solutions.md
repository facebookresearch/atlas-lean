# Right Wronskian of two normalized Weyl solutions

Let $A$ be the separated self-adjoint Sturm–Liouville realization on $(a,b)$ with regular left endpoint and weight $r\,dx$. Use the normalized right solution $u_b(z)=c(z)+m_b(z)s(z)$ for $z\in\rho(A)$, the resolvent set. Write $W_x(f,g)=f(x)g^{[1]}(x)-f^{[1]}(x)g(x)$, where $f^{[1]}=pf'$, and let $W_b$ denote the limit as $x\uparrow b$.

At a limit-circle right end impose the same test $W_b(v,u_b(z))=0$ for all $z$, with $v$ a real maximal-domain vector for which $W_b(v,\cdot)$ is not identically zero on the maximal domain. At a limit-point end no test is imposed. In either case, for all $z,w\in\rho(A)$,

$$
W_b(u_b(z),u_b(w))=0.
$$

## Depends on

- [Regular left basis and normalized right solution](regular-left-basis-and-normalized-right-solution.md)
- [Spectrum and resolvent set of a self-adjoint operator](../../../spectrum-of-self-adjoint-operators/the-spectrum-from-projections-of-open-intervals.md)
- [Maximal domain and endpoint Wronskians](../../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/minimal-and-maximal-sturm-liouville-domains/separate-endpoint-tests-for-the-minimal-operator-domain.md)

## Proof depends on

- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Expansion

Separate the maximal-domain check from the two endpoint cases. For the limit-circle case, track the common real boundary vector and the conjugation in the endpoint cancellation lemma. The right solutions need not satisfy the left boundary condition.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS GSM 157 (2014), §9.1, (9.3)–(9.7), p. 218, the regular endpoint observation on p. 219 and Lemma 9.5, (9.15)–(9.17), p. 222 (boundary cancellation); §9.2, the limit-point criterion before Theorem 9.6, (9.19)–(9.20) and Lemma 9.7, pp. 223–225 (separated tests and right solutions); §9.3, (9.54) and the end of the proof of Lemma 9.14, pp. 235–236.
