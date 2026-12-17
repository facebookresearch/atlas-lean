# Cosine-series temperature field on an interval

Let $L>0$ and $\kappa>0$. For an initial temperature profile $f:[0,L]\to\mathbb R$ with the following cosine coefficients, set $q_n=n\pi/L$. The integrals defining the coefficients are assumed to exist:

$$
a_n=\frac{2}{L}\int_0^L f(s)\cos(q_n s)\,ds,\qquad n=0,1,2,\ldots.
$$

For these coefficients, the cosine-series temperature field at position $0\leq x\leq L$ and time $t$ is the sum, wherever the series converges for $t\geq0$,

$$
U_f(x,t)=\frac{a_0}{2}+\sum_{n=1}^\infty a_n \exp(-\kappa q_n^2 t)\cos(q_n x).
$$

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.4.2, pp. 219–220 (coefficient normalization, including $n=0$; Theorem 4.4.1 is stated for piecewise smooth data on $[0,L]$); §4.6.3, p. 239 (series for the temperature).
