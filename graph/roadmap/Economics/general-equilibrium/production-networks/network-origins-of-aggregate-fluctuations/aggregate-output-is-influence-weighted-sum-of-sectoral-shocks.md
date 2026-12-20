# Aggregate output is an influence-weighted sum of sectoral shocks

In a [Cobb–Douglas input–output economy](cobb-douglas-input-output-economy.md) with influence vector $v$, let a competitive equilibrium have positive prices $p_i$, positive wage $h$ and positive outputs $x_i$, and write $\varepsilon = (\varepsilon_1, \dots, \varepsilon_n)$.

**Theorem.**

1. the following identity holds:

    $$\log h - \frac1n \sum_{j=1}^n \log p_j = v^{\top} \varepsilon + \kappa,$$

    where

    $$\kappa = \frac{\alpha \log \alpha + (1-\alpha)\log(1-\alpha)}{\alpha} + \frac{1-\alpha}{\alpha} \sum_{i,j:\, w_{ij} > 0} v_i\, w_{ij} \log w_{ij}$$

    depends only on $\alpha$ and $W$.

2. The influence vector is the vector of equilibrium sales shares: $v_i = p_i x_i / \sum_{j=1}^n p_j x_j$ for every $i$.

With the source's choice of the constant $A$ in the utility function and the price index normalized to one, part 1 reads $y = v^{\top}\varepsilon$ for the logarithm $y$ of real value added: aggregate output is a linear combination of the log sectoral shocks with the influence vector as weights.

## Depends on

- [Cobb–Douglas input–output economy](cobb-douglas-input-output-economy.md)
- [Competitive equilibrium of the Cobb–Douglas input–output economy](is-competitive-equilibrium.md)
- [Influence vector](influence-vector.md)

## Proof depends on

- [Neumann series for the Leontief inverse when row sums are below one](../../leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)

## Proof sketch

A proof page combines the first-order conditions $\ell_i = \alpha p_i x_i / h$ and $x_{ij} = (1-\alpha) p_i w_{ij} x_i / p_j$ with the production functions, weights the resulting equations by $v_i$ and uses $v^{\top}[I - (1-\alpha) W] = \frac{\alpha}{n} \mathbf 1^{\top}$; the sales shares follow from market clearing, $p_i x_i = h/n + (1-\alpha) \sum_j w_{ji} p_j x_j$, together with $\sum_i v_i = 1$, which the Neumann series linked above and $W\mathbf 1 = \mathbf 1$ give. The first-order conditions are derived in Appendix A of the source: positive output forces every input with a positive exponent to be positive, since a Cobb–Douglas product vanishes otherwise, so profit maximization at positive prices is interior, and the first-order conditions of the log of the production function give $\ell_i = \alpha p_i x_i / h$ and $x_{ij} = (1-\alpha) p_i w_{ij} x_i / p_j$; the same computation for the household's Cobb–Douglas utility gives spending shares $1/n$.

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 2 (the economy (1)–(2), Assumption 1, the degree, equations (3)–(5)), Section 3 (Assumption 2, equation (6), Definition 1 and Theorem 2) and Appendices A and C. Part 1 is the equation of Appendix A for $\log h$ before the normalization (12), with its constant $\mu$ written out.
