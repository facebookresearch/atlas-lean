# Compactly supported solutions for forcing with two vanishing moments

Let $I=(a,b)\subseteq\mathbb R$ be a nonempty open interval, possibly unbounded. Let $p,q,r$ be real measurable functions with $p,r>0$ almost everywhere and $1/p,q,r\in L^1_{\mathrm{loc}}(I)$, meaning Lebesgue integrability on every compact subinterval. For a locally absolutely continuous complex function $f$, let $f^{[1]}$ denote the locally absolutely continuous representative of $pf'$ if it exists, and for such $f$ set $\tau f=r^{-1}(-(f^{[1]})'+qf)$ almost everywhere. Here local absolute continuity means absolute continuity on every compact subinterval. Fix $c\in I$ and let $u_1,u_2$ be the unique real solutions of $\tau u_j=0$ almost everywhere for $j=1,2$, with locally absolutely continuous $u_j,u_j^{[1]}$ and initial data $(u_1(c),u_1^{[1]}(c))=(1,0)$ and $(u_2(c),u_2^{[1]}(c))=(0,1)$. Let $g\in L^2(I,r\,dx;\mathbb C)$ vanish almost everywhere outside a compact subset of $I$, where $dx$ denotes Lebesgue measure. If

$$
\int_I u_j(t)g(t)r(t)\,dt=0\qquad(j=1,2),
$$

then there is an $f\in L^2(I,r\,dx;\mathbb C)$ with a locally absolutely continuous representative that vanishes outside a compact subset of $I$, has a locally absolutely continuous quasi-derivative $f^{[1]}$, and satisfies $\tau f=g$ almost everywhere.

## Depends on

- [Inhomogeneous Sturm–Liouville initial-value problem](sturm-liouville-inhomogeneous-ivp.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Constancy of the modified Sturm–Liouville Wronskian](constant-sturm-liouville-wronskian.md)
- [Variation of parameters for the Sturm–Liouville equation](sturm-liouville-variation-of-parameters.md)

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §9.1, proof of Lemma 9.4, construction following (9.14), p. 221.
