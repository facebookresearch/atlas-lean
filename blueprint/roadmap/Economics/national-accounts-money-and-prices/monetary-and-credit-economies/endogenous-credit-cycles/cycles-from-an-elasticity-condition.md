# Cycles from an elasticity condition

In the [credit economy with limited commitment](credit-economy-with-limited-commitment.md), suppose the diversion bound
$U^1(x, y + y') + \bar\lambda y' \le U^1(x, y)$ holds for some $\bar\lambda > 0$ and all $x, y, y' \ge 0$, so that it holds for every
$\lambda \in (0, \bar\lambda]$; and let $V(\phi) = U^1[h(\phi), \phi]$ be type 1's period utility at the constrained contract. Assume
that $y^* > 0$, that $V(y^*) > 0$, and that $V$ is continuously differentiable on $(y^* - \delta, y^*]$ for some $\delta > 0$ (one-sided at $y^*$).
Let

$$\eta(\phi) = \frac{\phi\, V'(\phi)}{V(\phi)}$$

be the elasticity of $V$ wherever $V(\phi) > 0$. If $\eta(y^*) < -1$, then there are $\phi_s \in (0, y^*)$, $\beta \in (0, 1)$, $\pi \in (0, 1]$ and
$\lambda \in (0, \bar\lambda]$ such that $\phi_s$ is a steady state, $f(\phi_s) = \phi_s$, with $f$ differentiable at $\phi_s$ and $f'(\phi_s) < -1$. Every
$\beta$ below a positive bound that depends only on $\phi_s$ works, with $\pi/\lambda$ then determined by $\beta$. If moreover $\phi_s$ is
the unique positive steady state, there is a two-period cycle of the debt limit around $\phi_s$.

*Proof.* As $V$ and $V'$ are continuous on $(y^* - \delta, y^*]$, $V(y^*) > 0$ and $\eta(y^*) < -1$, there is $\phi_s \in (\max(0, y^* - \delta), y^*)$ with
$V(\phi_s) > 0$ and $\eta(\phi_s) < -1$. Put $e = -\eta(\phi_s) > 1$ and take any $\beta \in (0, 1)$ with $\beta < (e - 1)/(e + 1)$, which is
positive. Let $r = (1 - \beta)\phi_s/(\beta V(\phi_s)) > 0$, and choose $\pi = \min(1, r\bar\lambda)$ and $\lambda = \pi/r$, so $\pi \in (0, 1]$,
$\lambda \in (0, \bar\lambda]$ and $\pi/\lambda = r$. On $(0, y^*)$ the debt-limit map is $f(\phi) = (\beta\pi/\lambda)V(\phi) + \beta\phi$, so it is
differentiable at $\phi_s < y^*$ and

$$f(\phi_s) = \frac{\beta\pi}{\lambda}V(\phi_s) + \beta\phi_s = (1 - \beta)\phi_s + \beta\phi_s = \phi_s,$$

$$f'(\phi_s) = \frac{\beta\pi}{\lambda}V'(\phi_s) + \beta = (1 - \beta)\frac{\phi_s V'(\phi_s)}{V(\phi_s)} + \beta = \beta - (1 - \beta)e .$$

Now $\beta - (1 - \beta)e < -1$ if and only if $\beta(1 + e) < e - 1$, which is the choice of $\beta$. If $\phi_s$ is the unique positive
steady state, part 3 of [two-period cycles of the debt limit](two-period-credit-cycles.md) gives the cycle. $\square$

The source states this corollary in one sentence and argues it in the paragraph after it, choosing
$\beta\pi/[(1 - \beta)\lambda]$ so that $\phi_s$ is near $y^*$ and then $\beta$ and $\pi/\lambda$ so that $f'(\phi_s) < -1$. The page makes explicit
the regularity it uses (continuity of $V'$ near $y^*$, $V(y^*) > 0$, $y^* > 0$) and the admissibility of $\lambda$ under the model's diversion
bound. The page states the cycle under the uniqueness hypothesis of the cycle-existence result it uses. The proof is this page's own.

## Depends on

- [Credit economy with limited commitment](credit-economy-with-limited-commitment.md)

## Proof depends on

- [Two-period cycles of the debt limit](two-period-credit-cycles.md)

## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>, Section III: Corollary 1 and the paragraph after it, printed p.955 (the elasticity is defined in the display before Corollary 1 on the same page).
