# Weighted Volterra identity for left-endpoint solutions

Let $a<d$ be finite real numbers and let $q\in L^1((a,d),dx)$ be real-valued, with $dx$ denoting Lebesgue measure. Let $z\in\mathbb C\setminus\{0\}$ and choose $\kappa$ with $\kappa^2=-z$ and $\operatorname{Re}\kappa\ge 0$. Suppose $u:[a,d]\to\mathbb C$ is continuously differentiable, $u'$ is absolutely continuous, and $-u''+qu=zu$ almost everywhere on $(a,d)$. Write $A=u(a)$, $B=u'(a)$, and $v(x)=e^{-\kappa(x-a)}u(x)$. For every $x\in[a,d]$,

$$
\begin{aligned}
v(x)={}&A\frac{1+e^{-2\kappa(x-a)}}{2}+B\frac{1-e^{-2\kappa(x-a)}}{2\kappa}\\
&+\int_a^x \frac{1-e^{-2\kappa(x-t)}}{2\kappa}\,q(t)v(t)\,dt.
\end{aligned}
$$

The endpoint derivative is taken from the right at $a$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf, §9.1, Lemma 9.2, (9.10), pp. 219–220; §9.4, Problem 9.12, p. 241.
