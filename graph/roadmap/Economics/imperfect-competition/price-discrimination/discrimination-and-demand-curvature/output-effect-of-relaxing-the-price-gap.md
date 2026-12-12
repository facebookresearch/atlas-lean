# Output effect of relaxing the price gap

In [discrimination with a bounded price difference](price-difference-constrained-discrimination.md), with weak market
$w$, strong market $s$, interval $J$, demands $q_k$, profit functions $\pi_k$, elasticities $\varepsilon_k$, Lerner index
$L$, convexities $\alpha_k$ of direct demand, [curvatures of inverse demand](curvature-of-inverse-demand.md) $\sigma_k$ and
$r^* = p_s^* - p_w^*$, let $p_w(r)$ and $p_s(r)$ be the
[price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md) and put
$Q(r) = q_w(p_w(r)) + q_s(p_s(r))$, total output. For every $r \in (0, r^*)$, $Q$ is differentiable at $r$ and, with
$q_k'$, $\pi_k''$, $L$, $\alpha_k$, $\varepsilon_k$ and $\sigma_k$ of market $k$ evaluated at $p_k(r)$, writing
$L_k = L(p_k(r))$,

$$Q'(r) = \frac{-q_w'\,q_s'}{\pi_w'' + \pi_s''}\,\bigl[L_w\alpha_w - L_s\alpha_s\bigr], \qquad
\frac{-q_w'\,q_s'}{\pi_w'' + \pi_s''} > 0,$$

$$L_w\alpha_w - L_s\alpha_s = L_w\varepsilon_w\,(\sigma_w - \sigma_s) + \bigl(L_w\varepsilon_w - L_s\varepsilon_s\bigr)\,\sigma_s .$$

At a discriminatory price, $L(p_k^*)\,\varepsilon_k(p_k^*) = 1$.

By the chain rule $Q'(r) = q_w'\,p_w'(r) + q_s'\,p_s'(r)$, and the price paths give
$p_w'(r) = -\pi_s''/(\pi_w'' + \pi_s'')$ and $p_s'(r) = \pi_w''/(\pi_w'' + \pi_s'')$. With
$\pi_k'' = (2 - L_k\alpha_k)\,q_k'$ from the curvature of inverse demand,

$$Q'(r) = q_w'q_s'\bigl[(2 - L_w\alpha_w) - (2 - L_s\alpha_s)\bigr]/(\pi_w'' + \pi_s''),$$

which is the first formula; $q_w'q_s' > 0$
and $\pi_w'' + \pi_s'' < 0$. Both prices exceed $c \ge 0$ on the path, so $\sigma_k = \alpha_k/\varepsilon_k$ and
$L_k\alpha_k = L_k\varepsilon_k\,\sigma_k$, which gives the identity. At $p_k^*$, $L = 1/\varepsilon_k$ by the Lerner condition on
the curvature page.

## Depends on

- [Price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md)
- [Curvature of inverse demand in third-degree discrimination](curvature-of-inverse-demand.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section III, equations (6) and (7) ("Using the
    comparative statics formulae for prices, (1), the marginal output effect is
    $Q'(r) = (-q_w'q_s'/(\pi_w'' + \pi_s''))[L_w\alpha_w - L_s\alpha_s]$ … which has the sign of

    $$L_w\alpha_w - L_s\alpha_s = L_w\eta_w(\sigma_w - \sigma_s) + (L_w\eta_w - L_s\eta_s)\sigma_s$$

    "; "With discriminatory pricing
    $L\eta = 1$ in each market"). The source writes $\eta$ for the elasticity. The one-sided signs of $Q'(0)$ and $Q'(r^*)$
    are not stated here.
    Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
    numbering as there.
