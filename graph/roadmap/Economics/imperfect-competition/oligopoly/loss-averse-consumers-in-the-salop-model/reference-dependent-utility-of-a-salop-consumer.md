# Reference-dependent utility of a Salop consumer

There are $n \ge 2$ products located equidistant from each other on a circle of circumference $1$. A consumer's ideal
variety, or taste, $\chi$ is a point of the circle, and the consumers' prior about $\chi$ is the uniform distribution
on the circle; $d(\chi, y)$ is the distance between $\chi$ and a product $y$ along the circle. Each consumer buys exactly
one product: her utility from not consuming is $-\infty$. Her *intrinsic utility* from buying product $y$ at price $p$ is
$v - t\,d(\chi, y) - p$, the sum of her *satisfaction* $k_1 = v - t\,d(\chi, y)$ with the good and her intrinsic utility
$k_2 = -p$ from paying its price, where $v$ and $t$ are constants.

For a riskless consumption outcome $k = (k_1, k_2)$ and a riskless reference point $r = (r_1, r_2)$ in satisfaction and
money, her utility is

$$u(k \mid r) = k_1 + k_2 + \mu(k_1 - r_1) + \mu(k_2 - r_2),$$

where the *gain-loss utility* $\mu$ is two-piece linear with slope $1$ for gains and slope $\lambda > 1$ for losses:
$\mu(z) = z$ for $z \ge 0$ and $\mu(z) = \lambda z$ for $z < 0$. For a reference point given by a probability measure
$\Gamma$ on $\mathbb{R}^2$ with finite first moments, for which the integral exists because $|u(k \mid r)|$ is at most
an affine function of $|r_1| + |r_2|$, her utility is

$$U(k \mid \Gamma) = \int u(k \mid r)\,d\Gamma(r).$$

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Heidhues and B. Kőszegi, "Competition and price variation when consumers are loss averse", *American Economic Review* 98(4):1245–1268, 2008, <https://doi.org/10.1257/aer.98.4.1245>, Section I.A: the circle, tastes and intrinsic utility, the gain-loss utility, and equation (1), pp. 1247–1248.
