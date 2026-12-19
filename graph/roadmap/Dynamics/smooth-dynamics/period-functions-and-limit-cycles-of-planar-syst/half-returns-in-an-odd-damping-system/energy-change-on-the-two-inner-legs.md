# Energy change on the two inner legs

**Lemma (Teschl, §7.2, pp. 218–219, (7.29) and (7.31)).** Consider $x'=y-f(x)$, $y'=-x$ with odd $C^1$ damping $f$, negative on $(0,\alpha)$, with $f(\beta)=0$, positive on $(\beta,\infty)$, and $\liminf_{x\to\infty}f(x)>0$, where $0<\alpha\le\beta$. For a right-half-plane excursion from $(0,h)$ that crosses $x=\beta$ twice, write $a(h)$ and $b(h)$ for the outgoing and incoming ordinates there. Let $\Delta_1(h)$ be the change in $W(x,y)=(x^2+y^2)/2$ before the first crossing and $\Delta_3(h)$ the change after the second crossing up to the negative vertical axis. Then $\Delta_1(h)\to0$ as $h\to\infty$. The contribution $\Delta_3(h)$ is bounded for large $h$ and tends to zero if $b(h)\to-\infty$.

## Depends on

- [Two crossings of the outer section](two-crossings-of-the-outer-section.md)
- [Energy change in a half-return](energy-change-in-a-half-return.md)

## Comparison

Let $u_h(x)$ and $v_h(x)$ be the outgoing and incoming ordinates on $0\le x\le\beta$. Using $x$ as the integration variable on each leg gives

$$
\Delta_1(h)=\int_0^\beta\frac{-xf(x)}{u_h(x)-f(x)}\,dx,\qquad
\Delta_3(h)=\int_0^\beta\frac{-xf(x)}{f(x)-v_h(x)}\,dx.
$$

The denominators are positive. As $h$ increases, $u_h$ rises and $v_h$ falls by nonintersection, so the absolute value of each integrand is bounded by its value for any fixed lower excursion with two crossings. On the outgoing leg $u_h(x)\ge a(h)$, and $a(h)\to+\infty$; on the incoming leg $v_h(x)\le b(h)$. Since $f$ is bounded on $[0,\beta]$, the absolute integrands tend uniformly to zero in the respective infinite-ordinate cases. This comparison does not require the signed integrals to be monotone when $f$ changes sign on the strip.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=230), author's preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, conditions (i)–(iii), p. 216; (7.29), p. 218, and (7.31) with the comparison immediately following it, p. 219.
