# Energy loss between the outer crossings

**Lemma (Teschl, §7.2, (7.30), p. 218, and its comparison on p. 219).** Consider $x'=y-f(x)$, $y'=-x$ with odd $C^1$ damping $f$, negative on $(0,\alpha)$, with $f(\beta)=0$, positive on $(\beta,\infty)$, and $\liminf_{x\to\infty}f(x)>0$, where $0<\alpha\le\beta$. For large $h$, let $a(h)$ and $b(h)$ be the first and second ordinates at $x=\beta$ on the excursion from $(0,h)$. The change $\Delta_2(h)$ in $W(x,y)=(x^2+y^2)/2$ between these crossings is negative and bounded away from zero for all sufficiently large $h$.

## Depends on

- [Two crossings of the outer section](two-crossings-of-the-outer-section.md)
- [Energy change in a half-return](energy-change-in-a-half-return.md)

## Comparison

The ordinate decreases strictly between the crossings because $y'=-x$. Writing $X_h(y)$ for the abscissa on this arc gives

$$
\Delta_2(h)=-\int_{b(h)}^{a(h)}f(X_h(y))\,dy.
$$

The interior of the arc lies in $x>\beta$, so the integrand before the minus sign is positive. Fix an excursion with two crossings and a closed ordinate interval of positive length strictly inside its outer arc. On this interval its abscissa is bounded below by $\beta+\varepsilon$ for some $\varepsilon>0$. The outer arc of any higher excursion is to its right at the same ordinates: it is to the right at the reference arc's outgoing ordinate, and the two arcs cannot meet. The outer sign condition, compactness on bounded intervals, and $\liminf_{x\to\infty}f(x)>0$ bound $f$ below by a positive constant on $[\beta+\varepsilon,\infty)$. The fixed ordinate interval thus supplies a positive lower bound for the integral before the minus sign.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=230), author's preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, condition (iii), p. 216, and (7.30), p. 218, with the lower-bound observation at the top of p. 219.
