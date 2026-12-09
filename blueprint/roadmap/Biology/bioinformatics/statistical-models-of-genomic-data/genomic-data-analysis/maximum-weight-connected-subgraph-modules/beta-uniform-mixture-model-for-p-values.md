# Beta-uniform mixture model for p-values

This page defines the model used to decompose the aggregated p-values of all nodes of a protein–protein interaction network into a noise part and a signal part, and how its two parameters are estimated from the data.

**Setting.** Each of the $m$ network nodes carries one aggregated p-value (for example the order statistic of the gene's several p-values); these are $x_1, \dots, x_m$. In the model below, $\lambda$ is the mixture parameter, the weight of the noise component, and $a$ is the shape parameter of the signal component, the $\mathrm{Beta}(a, 1)$ distribution, whose density on $(0, 1]$ is $a x^{a-1}$. The sum $\sum_l$ runs over $l = 1, \dots, m$.

**Definition.** The aggregated p-values $x_1, \dots, x_m$ of all $m$ network nodes are modelled by the beta-uniform mixture

$$f(x \mid \lambda, a) = \lambda + (1 - \lambda)\, a\, x^{a - 1}, \qquad 0 < x \le 1,\ 0 \le \lambda \le 1,\ 0 < a < 1,$$

a uniform noise component with weight $\lambda$ and a $\mathrm{Beta}(a, 1)$ signal component; $(\hat\lambda, \hat a)$ maximize $\sum_{l} \log f(x_l \mid \lambda, a)$.

## Expansion

The mixture likelihood is maximized numerically (L-BFGS-B in the source, giving $\hat\lambda \approx 0.54$ and $\hat a \approx 0.28$ for the lymphoma data).

## Sources

- M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar, T. Müller, "Identifying functional modules in protein–protein interaction networks: an integrated exact approach", Bioinformatics (2008), Section 3.1.2, <https://doi.org/10.1093/bioinformatics/btn161> (PMC2718639).
