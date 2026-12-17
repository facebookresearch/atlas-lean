# Variation of parameters for the Sturm–Liouville equation

Let $I=(a,b)\subseteq\mathbb R$ be a nonempty open interval, possibly unbounded. Let $p,q,r$ be real measurable functions with $p,r>0$ almost everywhere and $1/p,q,r\in L^1_{\mathrm{loc}}(I)$, meaning Lebesgue integrability on every compact subinterval. For a locally absolutely continuous complex function $f$, let $f^{[1]}$ denote the locally absolutely continuous representative of $pf'$ if it exists, and for such $f$ set $\tau f=r^{-1}(-(f^{[1]})'+qf)$ almost everywhere. Here local absolute continuity means absolute continuity on every compact subinterval. Fix $c\in I$ and $z\in\mathbb C$. Let $g:I\to\mathbb C$ be measurable with $rg\in L^1_{\mathrm{loc}}(I)$, and let $u_1,u_2:I\to\mathbb C$ solve $(\tau-z)u_j=0$ almost everywhere, with $u_j,u_j^{[1]}$ locally absolutely continuous for $j=1,2$. Assume that their modified Wronskian $W_x(u_1,u_2)=u_1(x)u_2^{[1]}(x)-u_1^{[1]}(x)u_2(x)$ equals $1$ for all $x\in I$. The pairs $(f,f^{[1]})$ with locally absolutely continuous components solving $(\tau-z)f=g$ almost everywhere are exactly the pairs of the form

$$
\begin{pmatrix} f(x) \\ f^{[1]}(x) \end{pmatrix}
=
\begin{pmatrix} u_1(x) \\ u_1^{[1]}(x) \end{pmatrix}
\left(A+\int_c^x u_2(t)g(t)r(t)\,dt\right)
+
\begin{pmatrix} u_2(x) \\ u_2^{[1]}(x) \end{pmatrix}
\left(B-\int_c^x u_1(t)g(t)r(t)\,dt\right),
$$

where $A,B\in\mathbb C$ and the integrals are oriented from $c$ to $x$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Inhomogeneous Sturm–Liouville initial-value problem](sturm-liouville-inhomogeneous-ivp.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §9.1, Lemma 9.2, (9.10), pp. 219–220.
