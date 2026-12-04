
# The ergodic density of beliefs

In the [job-matching economy with learning](job-matching-economy-with-learning.md), with separation threshold $\underline p < p_0$, let $q = \sqrt{1/4 + 2\delta/s^2}$. A *stationary density of beliefs* of employed workers is a function $f$ on $[\underline p, 1]$ that is continuous, twice differentiable off $p_0$, and satisfies:

- the forward equation $(\Sigma f)'' - \delta f = 0$ on $(\underline p, p_0) \cup (p_0, 1)$;
- $f(\underline p+) = 0$;
- inflow into employment balances outflow,

    $$\Sigma(p_0)\, \bigl[f'(p_0-) - f'(p_0+)\bigr] = \delta \int_{\underline p}^1 f + \Sigma(\underline p)\, f'(\underline p+);$$

- outflow from unemployment balances inflow,

    $$\lambda \Bigl[1 - \int_{\underline p}^1 f\Bigr] = \delta \int_{\underline p}^1 f + \Sigma(\underline p)\, f'(\underline p+).$$

There are unique positive constants $c_0$ and $c_1$ such that the stationary density is

$$f(p) = \Bigl\{ c_0 \Bigl[ \Bigl( \frac{1 - \underline p}{\underline p}\, \frac{p}{1 - p} \Bigr)^{2q} - 1 \Bigr] \mathbb 1\{p < p_0\} + c_1 \mathbb 1\{p \ge p_0\} \Bigr\}\; p^{-3/2 - q} (1 - p)^{-3/2 + q}.$$

It vanishes at $\underline p$, is positive on $(\underline p, 1)$, and is decreasing on $[p_0, 1]$ when $\delta \ge s^2$.

## Depends on

- [Job-matching economy with learning about match quality](job-matching-economy-with-learning.md)
- [Power solutions of the learning equation](power-solutions-of-the-learning-equation.md)

## Proof depends on

- [Power solutions of the learning equation](power-solutions-of-the-learning-equation.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the forward equation is solved. With $h = \Sigma f$ it becomes $\Sigma h'' = \delta h$, so on each side of $p_0$, $h$ is a combination of the power solutions $g_{1/2 \pm q}$ and $f = h/\Sigma$. Integrability near $1$ excludes one of them above $p_0$, and $f(\underline p+) = 0$ fixes the combination below $p_0$; this gives the displayed form (proof obligation);
- continuity at $p_0$ and the two flow balances are shown to give a linear system with a unique positive solution $(c_0, c_1)$ (proof obligation);
- positivity on $(\underline p, 1)$ follows from $c_0, c_1 > 0$; on $[p_0, 1]$, $(\log f)'(p) = (3p - 1 - y)/(p(1 - p))$ with $y = \tfrac12 + q$, which is negative there when $y \ge 2$, that is, when $\delta \ge s^2$ (proof obligation).

## Sources
- G. Moscarini, "Job matching and the wage distribution", *Econometrica* 73(2):481–516, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00586.x> (version read: the typeset journal article): Section 5, the forward equation (5.1), the boundary conditions (5.2)–(5.4), and Proposition 4 with (5.5) (p. 494); and the Appendix, "Solving for the Ergodic Distribution", with $\psi = 0$ (pp. 511–512), for the general solution

    $$f_i(p) = C_{if}\, p^{-1-\gamma_i} (1 - p)^{\gamma_i - 2} + k_{if}\, p^{\gamma_i - 2} (1 - p)^{-1-\gamma_i}$$

    and the form of $f$ used here. The solutions of (5.1) used here, with $\Sigma(p) = \tfrac12 s^2 p^2 (1 - p)^2$, are derived on this page: $p^{-3/2 \mp q} (1 - p)^{-3/2 \pm q}$, from the power solutions of the learning equation.
