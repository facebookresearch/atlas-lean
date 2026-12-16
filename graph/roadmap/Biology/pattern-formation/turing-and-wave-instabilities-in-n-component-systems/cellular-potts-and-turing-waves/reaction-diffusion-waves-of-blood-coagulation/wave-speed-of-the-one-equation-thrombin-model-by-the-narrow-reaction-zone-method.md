# Wave speed of the one-equation thrombin model by the narrow reaction zone method

Let $n \ge 2$ be an integer, let $b, \sigma, D > 0$, and let $f(w) = b\,w^n(1-w) - \sigma w$ be the reaction term of $\partial_t u = D\,\Delta u + f(u)$. Let $w_* \in (0,1)$ satisfy $b\,w_*^{\,n-1}(1-w_*) = \sigma$, assume that every $w \in (0,1)$ with $b\,w^{n-1}(1-w) = \sigma$ satisfies $w \le w_*$, and assume $(n-1)/n < w_*$. Put

$$
I = \int_0^{w_*} b\,w^n(1-w)\,\mathrm{d}w, \qquad A = 4bD\Big(\frac{w_*^{\,n-1}}{n+1} - \frac{w_*^{\,n}}{n+2}\Big), \qquad \hat c_1 = \frac{A - 2D\sigma}{\sqrt{2A}} .
$$

For a real number $c$ let $\lambda = \big(-c - \sqrt{c^2 + 4D\sigma}\big)/(2D)$, let $w_+(x) = w_*\,e^{\lambda x}$ (the branch ahead of the front) and $w_-(x) = w_*$ (the branch behind it), and let $w(x) = w_-(x)$ for $x \le 0$ and $w(x) = w_+(x)$ for $x > 0$. Then:

1. $f(0) = f(w_*) = 0$, $f'(0) < 0$ and $f'(w_*) < 0$;
2. $I = b\Big(\dfrac{w_*^{\,n+1}}{n+1} - \dfrac{w_*^{\,n+2}}{n+2}\Big)$, $A = \dfrac{4D}{w_*^2}\,I$ and $A > 0$;
3. for every real $c$: $\lambda < 0$; $w_+' = \lambda w_+$ and $w_+'' = \lambda^2 w_+$ on $\mathbb{R}$, and $w_-' = w_-'' = 0$; $D w_+'' + c w_+' - \sigma w_+ = 0$ for $x > 0$ and $D w_-'' + c w_-' = 0$ for $x < 0$; $w_+(0) = w_-(0) = w_*$; $w$ is continuous and non-increasing, $w(x) \to w_*$ as $x \to -\infty$ and $w(x) \to 0$ as $x \to +\infty$; $w'(x) \to \lambda w_*$ as $x \to 0^+$ and $w'(x) \to 0$ as $x \to 0^-$; the jump condition $(w_+'(0))^2 - (w_-'(0))^2 = \frac{2}{D} I$ holds if and only if $c^2 + c\sqrt{c^2 + 4D\sigma} + 2D\sigma = A$, and this holds if and only if $c = \hat c_1$;
4. exactly one real $c$ satisfies the jump condition (no sign condition on $c$ is imposed);
5. if $n = 3$, $\sigma = 1$ and $b = M_1 M_2 M_3$ (the dimensionless thrombin case), then $A = 4 M_1 M_2 M_3 D\big(\frac{w_*^2}{4} - \frac{w_*^3}{5}\big)$ and $\hat c_1 = \frac{A - 2D}{\sqrt{2A}}$.

## Remarks

The source's claims beyond the statement above (Galochkina, Bouchnita, Kurbatova and Volpert, Section 5.3.1 after eq. (32)): "This formula gives a good approximation of the wave speed found numerically for n ≥ 3 (Fig. 4). The approximation improves with growth of n. The obtained formula gives an estimation of the speed from below (see Appendix B for the justification of the method)." The source takes $w_*$ as "the maximal solution of the equation F(u) = σu" (Appendix B); it states no condition corresponding to $(n-1)/n < w_*$ or $n \ge 2$.

## Sources

- Tatiana Galochkina, Anass Bouchnita, Polina Kurbatova and Vitaly Volpert, "Reaction-diffusion waves of blood coagulation", arXiv (2016), Section 5 (reduction to a single equation, dimensionless model, narrow reaction zone and piecewise linear speed estimates) and Appendix B, <https://doi.org/10.48550/arXiv.1604.07635>.
- Galochkina, Bouchnita, Kurbatova and Volpert, "Reaction-diffusion waves of blood coagulation", *Mathematical Biosciences* 288 (2017), 130–139, doi 10.1016/j.mbs.2017.03.008. Locators are those of arXiv:1604.07635v1, the version read.
- Ya. B. Zeldovich and D. A. Frank-Kamenetskii, "A theory of thermal propagation of flame", Acta Physicochimica URSS 9 (1938).
