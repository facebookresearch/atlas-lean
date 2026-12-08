# Algebraic and logarithmic model functions

On the slit plane $\mathbb C\setminus[1,\infty)$, set $L(w)=-\operatorname{Log}(1-w)$, with $\operatorname{Log}$ the principal complex logarithm. Set $H(w)=L(w)/w$ for $w\ne0$ and $H(0)=1$, the removable value. The standard family consists of the functions

$$
M_{a,b}(w)=\exp(-a\operatorname{Log}(1-w))\,H(w)^b,\qquad a,b\in\mathbb C.
$$

Take $H^b=\exp(b\operatorname{Log}H)$ with the principal logarithm; this gives value $1$ at $0$. To see why this determination works throughout the slit plane, use $H(w)=\int_0^1(1-tw)^{-1}\,dt$. The value is positive for real $w<1$; for nonreal $w$ the imaginary part has the same sign as $\operatorname{Im}w$. Thus $H$ avoids the nonpositive real axis. Division by $w$ gives a holomorphic model at the origin even for nonintegral $b$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.2, Theorem VI.2 and footnote 3, p. 385](https://ac.cs.princeton.edu/home/AC.pdf); [§VI.4, Eq. (29), p. 393](https://ac.cs.princeton.edu/home/AC.pdf).
