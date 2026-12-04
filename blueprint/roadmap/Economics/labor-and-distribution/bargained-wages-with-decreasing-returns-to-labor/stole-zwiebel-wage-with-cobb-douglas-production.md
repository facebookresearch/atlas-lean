
# Closed-form Stole–Zwiebel wage with Cobb–Douglas production

In the [Stole–Zwiebel wage equation](stole-zwiebel-wage-equation.md), let $F(n) = n^{\alpha}$ with $\alpha \in (0, 1]$. Then the wage schedule

$$w(n) = \eta \Bigl[ \frac{p x \alpha\, n^{\alpha - 1}}{1 - \eta (1 - \alpha)} + \beta f \frac{c}{q} \Bigr] + (1 - \eta)\, b, \qquad n > 0,$$

solves the Stole–Zwiebel wage equation and satisfies the boundary condition $\lim_{n \to 0^+} w(n)\, n = 0$, and it is the only differentiable $w \colon (0, \infty) \to \mathbb R$ that does both. For $\alpha = 1$ it is the constant wage $\eta (p x + \beta f c / q) + (1 - \eta) b$.

## Depends on

- [Stole–Zwiebel wage equation](stole-zwiebel-wage-equation.md)

## Proof depends on

- [Zero derivative within a closed interval gives a constant function](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): used for uniqueness. *Existence* is direct computation: the denominator $D = 1 - \eta (1 - \alpha)$ is positive because $\eta \le 1$ and $\alpha > 0$. With $A = \eta p x \alpha / D$, the schedule is $w(n) = A n^{\alpha - 1} + B$ with $B = \eta \beta f c / q + (1 - \eta) b$, so $w'(n)\, n = A (\alpha - 1) n^{\alpha - 1}$. The right-hand side of the equation is then

    $$\eta p x \alpha\, n^{\alpha - 1} - \eta A (\alpha - 1) n^{\alpha - 1} + B,$$

    and $\eta p x \alpha - \eta (\alpha - 1) A = A [D + \eta (1 - \alpha)] = A$, so it equals $w(n)$. Also $w(n)\, n = A n^{\alpha} + B n \to 0$ as $n \to 0^+$, because $\alpha > 0$. *Uniqueness*: if $w_1, w_2$ both solve the equation and satisfy the boundary condition, then $d = w_1 - w_2$ satisfies $\eta n d'(n) + d(n) = 0$ for $n > 0$. By the product and power rules, $g(n) = n^{1/\eta} d(n)$ has

    $$g'(n) = \eta^{-1} n^{1/\eta - 1} \bigl[ d(n) + \eta n d'(n) \bigr] = 0$$

    on $(0, \infty)$. Applying the cited page on every interval $[a, n] \subset (0, \infty)$ makes $g$ equal to a constant $K$, so $d(n)\, n = K n^{1 - 1/\eta}$. The boundary conditions give $d(n)\, n \to 0$ as $n \to 0^+$. If $\eta < 1$ then $n^{1 - 1/\eta} \to \infty$, and if $\eta = 1$ then $d(n)\, n = K$ for all $n$; in both cases $K = 0$, so $w_1 = w_2$.

## Sources
- M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and unemployment flows", *American Economic Journal: Macroeconomics* 5(1):1–48, 2013, <https://doi.org/10.1257/mac.5.1.1> (version read: the peer-reviewed version in the University of Edinburgh repository, <https://www.pure.ed.ac.uk/ws/portalfiles/portal/8518753/ELSBY_2013_Marginal_jobs_heterogeneous_firms_and_unemployment_flows.pdf>): Section I.B, equation (10) and footnote 16 (the solution of (9) for $F(n) = n^{\alpha}$, with the constant of integration fixed by the boundary condition, following Cahuc and Wasmer).
