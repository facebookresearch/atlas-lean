# Score equations of the Poisson dN/dS model under a hypothesis on the ratios

Let the
data be compatible and let `θ` satisfy the hypothesis given by the grouping `g`. Then `θ`
maximizes the log-likelihood over that hypothesis if and only if

* the fitted total of every class equals its observed total, `∑_k n (i, k) = ∑_k μ (i, k)`, and
* for every group `G'` other than that of the synonymous impact, the fitted total of the cells
  whose impact lies in `G'` equals their observed total.

These are the stationarity conditions of the log-likelihood in `log (t r_i)` and in the
logarithms of the free ratios; the log-likelihood is concave in these coordinates, so they are
also sufficient.

## Sources

- I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21 (PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection".
