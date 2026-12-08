# The warm-glow contribution economy

Individuals $h$ in an index set $H$, of total measure one with distribution $\mu$, have utilities $u^h(c, z, g, G)$
non-decreasing in private consumption $c$, contributions $g$ and the per capita level $G$ of the contribution good, and
decreasing in earnings $z$; contributions thus give private (warm glow) and public benefits. The government taxes earnings
at the flat rate $s$, contributions at the rate $t$, pays a lump sum $R$ and contributes $G_0 \ge 0$ per capita. Individual
$h$ takes $G$ as given and maximizes $u^h$ subject to $c + (1 + t) g \le (1 - s) z + R$, with indirect utility
$v^h(1 - s, 1 + t, R, G)$, earnings $z^h$ and contributions $g^h$. Average earnings and private contributions at given tax
parameters and given $G_0$ are $\bar Z(1 - s, 1 + t, R, G_0) > 0$ and $\bar G(1 - s, 1 + t, R, G_0) > 0$, so $G = G_0 + \bar G$, and
$\bar G_{G_0}$ measures crowding out.

The government maximizes $W = \int \lambda^h v^h(1 - s, 1 + t, R, \bar G + G_0)\,d\mu(h)$ with weights $\lambda^h$ subject to
$s \bar Z + t \bar G \ge R + G_0 + E$, where $E$ is exogenous government consumption per capita. With $\kappa > 0$ the multiplier of this constraint:

- the *social marginal value of consumption* of $h$ is $b^h = \lambda^h v^h_R / \kappa$, with averages
  $b(R) = \int b^h\,d\mu$, $b(Z) = \int z^h b^h\,d\mu / \bar Z$ and $b(G) = \int g^h b^h\,d\mu / \bar G$;
- the *external effect* of the contribution good is $e = \int \lambda^h v^h_G\,d\mu / \kappa$;
- the *earnings elasticity* is $e_Z = (1 - s)\,\bar Z_{1-s} / \bar Z$, the *price response of contributions* is
  $q = -\bar G_{1+t} / \bar G$, and $\hat G_R = \int z^h g^h_R\,d\mu / \bar Z$ is the earnings-weighted income effect on
  contributions.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Emmanuel Saez, "The optimal treatment of tax expenditures", *Journal of Public Economics* 88(12) (2004), 2657–2684, <https://doi.org/10.1016/j.jpubeco.2003.09.004>, Section 2 (the individual program, crowding out and the government program, definitions (6) of $e$ and of the
  weights $b$) and Section 3.1 (the elasticity $e_Z$, the price response $q$ and $\hat G_R$). $\bar Z > 0$ and $\bar G > 0$ are added so that the averages $b(Z)$, $b(G)$ and the ratios $e_Z$, $q$ are defined.
