# Cobb–Douglas input–output economy and its influence vector

An economy with $n$ sectors $I = \{1, \dots, n\}$ has a labor share $\alpha \in (0,1)$, an input–output matrix $W = (w_{ij})$ with $w_{ij} \ge 0$ and every row sum equal to one, $\sum_{j=1}^n w_{ij} = 1$, and independent sectoral productivity shocks $z_i = e^{\varepsilon_i}$, where $\varepsilon_i$ has distribution $F_i$. A representative household supplies one unit of labor inelastically and has utility $A \prod_{i=1}^n c_i^{1/n}$ over consumption, $A > 0$ a normalization constant. Sector $i$ is competitive and produces

$$x_i = z_i^{\alpha}\, \ell_i^{\alpha} \prod_{j=1}^n x_{ij}^{(1-\alpha) w_{ij}}$$

from labor $\ell_i$ and quantities $x_{ij}$ of the goods $j$; $w_{ij}$ is the share of good $j$ in sector $i$'s intermediate inputs. A *competitive equilibrium* consists of prices $p_i$, a wage $h$, consumption $c_i$ and quantities $\ell_i, x_i, x_{ij}$ such that the household maximizes utility, each sector maximizes profit, and markets clear: $c_i + \sum_j x_{ji} = x_i$ for every $i$ and $\sum_i \ell_i = 1$.

- The *degree* of sector $i$ is $d_i = \sum_{j=1}^n w_{ji}$, including the term $j = i$, its total weight as a supplier of inputs to all sectors; $\bar d = \frac1n \sum_i d_i$ is the average degree, and the *coefficient of variation* of the degrees is

    $$CV = \frac{1}{\bar d} \bigl[\frac{1}{n-1} \sum_{i=1}^n (d_i - \bar d)^2\bigr]^{1/2}.$$

- The *influence vector* is

    $$v = \frac{\alpha}{n} \bigl[I - (1-\alpha) W^{\top}\bigr]^{-1} \mathbf 1.$$

    The inverse exists because the nonnegative matrix $(1-\alpha) W$ has row sums $1 - \alpha < 1$, so $I - (1-\alpha) W$, and with it its transpose, is [invertible](../../leontief-input-output-model/is-unit-one-sub-of-row-sum-lt-one.md).

## Depends on

- [Invertibility of 1 − A when row sums are below one](../../leontief-input-output-model/is-unit-one-sub-of-row-sum-lt-one.md)

## Proof depends on

No further page. The invertibility claim in the definition of $v$ uses the page listed under Depends on, applied to the nonnegative matrix $(1-\alpha)W$, whose row sums are $1-\alpha < 1$; it gives that $I - (1-\alpha)W$ is invertible. Its transpose $I - (1-\alpha)W^{\top}$ is then invertible too, with inverse $\bigl((I - (1-\alpha)W)^{-1}\bigr)^{\top}$.

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 2 (the economy (1)–(2), Assumption 1, the degree, equations (3)–(5)), Section 3 (Assumption 2, equation (6), Definition 1 and Theorem 2) and Appendices A and C.
