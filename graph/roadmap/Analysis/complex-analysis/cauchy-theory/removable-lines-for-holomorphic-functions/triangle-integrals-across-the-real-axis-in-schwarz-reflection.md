# Triangle integrals across the real axis in Schwarz reflection

Let $U\subseteq\mathbb C$ be a domain invariant under complex conjugation. Let $f$ be continuous on $U\cap\{\operatorname{Im}z\ge0\}$, holomorphic where $\operatorname{Im}z>0$ in $U$, and real-valued on $U\cap\mathbb R$. Keep $F(z)=f(z)$ on the closed upper side and put $F(z)=\overline{f(\bar z)}$ on the lower side.

For every nondegenerate closed filled triangle $T\subset U$, including one that crosses the real line,

$$\int_{\partial T}F(\zeta)\,d\zeta=0.$$

More precisely, cut $T$ along the real axis and triangulate the pieces of positive area. For each resulting triangle $S$ choose $\sigma=1$ on the upper side and $\sigma=-1$ on the lower side. Even if $S$ has a vertex or a whole edge on the axis, its positively oriented boundary integral is the limit of the zero boundary integrals on $S+\sigma i\varepsilon$ as $\varepsilon\downarrow0$. No holomorphy of $F$ on the axis is used in this test.

## Related topics

- [Continuous functions holomorphic off the coordinate axes are entire](differentiable-of-continuous-of-differen.md): the whole-plane removability theorem treats the union of both coordinate axes. Here the calculation is local to a triangle and supplies the Morera test for the reflected data.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=221), v1.10 (November 5, 2026), §10.1, proof of Theorem 10.1.1, pp. 220–221, especially Figure 10.1 and the translated-triangle integral on printed p. 221. The one-side zero integral is the filled-triangle case of Theorem 3.2.9, pp. 63–65. The local primitive calculation above verifies that input without assuming reflection across the line.
