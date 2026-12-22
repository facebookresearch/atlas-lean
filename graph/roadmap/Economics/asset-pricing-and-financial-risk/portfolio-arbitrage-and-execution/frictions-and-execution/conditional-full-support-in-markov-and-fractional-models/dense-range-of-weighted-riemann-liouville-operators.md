# Dense range of a weighted Riemann–Liouville operator

Let $0 < v < T$ and $0 < H < 1/2$, let $(\gamma, \beta)$ be either $(1/2 - H, H - 1/2)$ or $(2H, 1/2 - H)$, so that $\gamma \in (0, 1)$, let $C_0[v, T]$ be the real continuous functions on $[v, T]$ vanishing at $v$, with the uniform norm, extend each $f \in C_0[v, T]$ by $0$ to $[0, v)$. For the Riemann–Liouville fractional integral

$$(I^\gamma_{0+} h)(t) = \frac{1}{\Gamma(\gamma)} \int_0^t (t - s)^{\gamma - 1} h(s)\, ds,$$

the operator $(L f)(t) = I^\gamma_{0+}\bigl(s^\beta f(s)\bigr)(t)$, $t \in [v, T]$, maps $C_0[v, T]$ into itself, is continuous, and has dense range.

The two choices of $(\gamma, \beta)$ give the operators $L_1$ and $L_2$ of the source.

## Depends on

- [The beta integral in terms of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-beta-relation.md)

## Proof depends on

- [The beta integral in terms of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-beta-relation.md)
- [Weierstrass approximation theorem on the unit interval](../../../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/dense-polynomial-functions.md)
- [Dominated convergence theorem](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Proof

Let $h(s) = s^\beta f(s)$ on $[v, T]$ and $h = 0$ on $[0, v)$. Since $f(v) = 0$ and $s^\beta$ is continuous on $[v, T]$, $h$ is continuous and bounded on $[0, T]$, with $\|h\|_\infty \le c_\beta \|f\|_\infty$, $c_\beta = \max(v^\beta, T^\beta)$.

1. *Into $C_0[v, T]$.* $(Lf)(t) = \Gamma(\gamma)^{-1} \int_0^t u^{\gamma - 1} h(t - u)\, du$. For $t_k \to t$ the integrands $u^{\gamma - 1} h(t_k - u) 1_{\{u \le t_k\}}$ converge for $u \ne t$ and are dominated by $\|h\|_\infty u^{\gamma - 1}$, integrable on $[0, T]$; dominated convergence, applied to the positive and negative parts of $h$, shows that $Lf$ is continuous. Since $h = 0$ on $[0, v)$, $(Lf)(v) = 0$.
2. *Continuity.*

    $$|(Lf)(t) - (Lg)(t)| \le \Gamma(\gamma)^{-1} c_\beta \|f - g\|_\infty \int_0^T u^{\gamma - 1}\, du = \frac{c_\beta T^\gamma}{\Gamma(\gamma + 1)} \|f - g\|_\infty.$$

3. *Powers in the range.* For $\alpha > 0$ let $g_\alpha(s) = (s - v)^\alpha s^{-\beta}$ on $[v, T]$, which lies in $C_0[v, T]$. Substituting $s = v + u$,

    $$(L g_\alpha)(t) = \frac{1}{\Gamma(\gamma)} \int_0^{t - v} (t - v - u)^{\gamma - 1} u^\alpha\, du = \frac{\Gamma(\alpha + 1)}{\Gamma(\alpha + \gamma + 1)} (t - v)^{\alpha + \gamma}$$

    by the beta integral. Taking $\alpha = n - \gamma > 0$ for integers $n \ge 1$ shows that every polynomial in $t - v$ without constant term lies in the range.

4. *Density.* By the Weierstrass approximation theorem on $[0, 1]$ and the affine change of variable $t = v + (T - v) x$, polynomials are dense in $C[v, T]$. For $f \in C_0[v, T]$ and a polynomial $p$ with $\|f - p\|_\infty < \delta$, the polynomial $p - p(v)$ has no constant term in $t - v$ and $\|f - (p - p(v))\|_\infty < 2\delta$, since $|p(v)| = |p(v) - f(v)| < \delta$.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.2, Lemmas 4.3 and 4.4 and their proofs. This page states the estimates with the normalizing factor $1 / \Gamma(\gamma)$ and names the constant in the image of $g_\alpha$.
