# Stationary equilibrium with money in the utility function

In the [money-in-the-utility-function economy](money-in-the-utility-function-economy.md), with $\beta < \mu$ and $\iota = (\mu - \beta)/\beta$, suppose that $u$, $v$ and $\ell$ are differentiable.

1. *Lemma 7.* In every stationary monetary equilibrium with $m_{t+1} > 0$, positive consumption and positive labor supplies,

    $$\phi = \frac{\varepsilon}{\varepsilon - 1}B,\qquad c_1 = h_1 = y_1 = D(\phi),\qquad c_2 = h_2 = y_2 = x^\star,\qquad \pi = \frac1\varepsilon\phi D(\phi),$$

    $$\iota = \frac{A}{\phi}\ell'(\mathcal Z_1),\qquad \mathcal Z_2 = \phi\mathcal Z_1 .$$

2. *Matching the payments economy.* Let $0 < \alpha < 1$, $0 < \theta < 1$, $\iota > 0$, $\underline\kappa > 0$, $\varphi^n < u'(0)$ and $\iota < \bar\iota$, as on the linked page, and set $\ell = \log$ and

    $$A = \frac{\iota(1 - \alpha)(1 + \iota)}{1 + \alpha\theta\iota}\kappa D\Bigl(\frac{1 + \iota}{1 + \alpha\theta\iota}\kappa\Bigr),\qquad B = \frac{1 + [1 - \alpha(1 - \theta)]\iota}{1 + \alpha\theta\iota}\kappa,\qquad \varepsilon = \frac{1 + \iota}{\alpha(1 - \theta)\iota} .$$

    Then the conditions of part 1 give $\phi = (1 + \iota)\varphi^m$, with $\varphi^m = \kappa/(1 + \alpha\theta\iota)$ as in the [stationary monetary equilibrium](stationary-monetary-equilibrium.md), so that $c_1 = D((1 + \iota)\varphi^m)$ and
    $c_2 = x^\star$, as there; and

    $$\pi = \alpha(1 - \theta)\iota\varphi^mD((1 + \iota)\varphi^m),\qquad \mathcal Z_1 = (1 - \alpha)D((1 + \iota)\varphi^m) .$$

*Proof.*

- *Agents.* With multiplier $\lambda_t$ on the budget constraint, interior consumption and labor give $u'(c_{1t}) = \lambda_tP_{1t}$, $v'(c_{2t}) = \lambda_tP_{2t}$, $B = \lambda_tw_{1t}$ and $1 = \lambda_tP_{2t}$,
    so $v'(c_{2t}) = 1$, $u'(c_{1t}) = \phi_t$ and $w_{1t} = BP_{2t}$. With $m_{t+1} > 0$ the Euler equation for money holds with equality:

    $$\lambda_t = \beta\Bigl[\frac{A}{P_{1t+1}}\ell'\Bigl(\frac{m_{t+1}}{P_{1t+1}}\Bigr) + \lambda_{t+1}\Bigr] .$$

    In a stationary equilibrium $m_{t+1} = M_{t+1}$ and $P_{2t+1}/P_{2t} = \mu$, so it reads $\mu/\beta = A\ell'(\mathcal Z_1)/\phi + 1$, which is $\iota = A\ell'(\mathcal Z_1)/\phi$.

- *Firms.* The final-good firm's demands are $Y_t(p) = (P_{1t}/p)^\varepsilon y_{1t}$, with $P_{1t} = (\int_0^1p_t(i)^{1-\varepsilon}di)^{1/(1-\varepsilon)}$. An intermediate firm maximizes
    $(p - w_{1t})Y_t(p)$, whose first-order condition gives $p_t(i) = \varepsilon w_{1t}/(\varepsilon - 1)$ for all $i$. Hence $P_{1t} = p_t(i)$, every $y_t(i) = y_{1t} = h_t(i)$, and each firm's profit is
    $(p_t(i) - w_{1t})y_{1t} = P_{1t}y_{1t}/\varepsilon$.

- *Part 1.* So $\phi = P_{1t}/P_{2t} = \varepsilon B/(\varepsilon - 1)$ and $c_1 = D(\phi)$; market clearing for good 1 gives $c_1 = y_1 = h_1$, and $c_2 = h_2 = y_2 = x^\star$ by $v'(c_2) = 1$ and the linear
    technology. Then $\pi = \phi y_1/\varepsilon$, and $\mathcal Z_2 = \phi\mathcal Z_1$ by definition.

- *Part 2.* The two expressions $1 + [1 - \alpha(1 - \theta)]\iota$ and $1 + \iota - \alpha(1 - \theta)\iota$ coincide, so

    $$\frac{\varepsilon}{\varepsilon - 1} = \frac{1 + \iota}{1 + [1 - \alpha(1 - \theta)]\iota},\qquad \phi = \frac{(1 + \iota)\kappa}{1 + \alpha\theta\iota} = (1 + \iota)\varphi^m .$$

    Then $\pi = \phi D(\phi)/\varepsilon$, which is $\alpha(1 - \theta)\iota\varphi^mD(\phi)$, and with $\ell' = 1/\mathcal Z$, $\mathcal Z_1 = A/(\iota\phi) = (1 - \alpha)D(\phi)$. $\square$

The source states Lemma 7 as a characterization of the stationary monetary equilibrium and proves it from these first-order conditions; this
page states the conditions they imply, with differentiability and positive quantities made explicit. Part 2 is the source's statement in its
Section 7.3, items (i)–(iv), that the parametrization implements the same real allocation, profits and real balances; the existence of the
equilibrium of part 1, the source's discussion of the Kareken–Wallace–Lucas critique and its footnote on an alternative normalization are not
stated here. The proofs of part 2 are this page's own algebra.

## Depends on

- [Money-in-the-utility-function economy](money-in-the-utility-function-economy.md)
- [Stationary monetary equilibrium](stationary-monetary-equilibrium.md)

## Proof depends on

None.

## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>, Section 7.3, equations (35)–(38) and items (i)–(iv) (pp.1200–1201), and the supplementary material, Appendix E, Lemma 7 and its proof (supplement pp.27–29).
