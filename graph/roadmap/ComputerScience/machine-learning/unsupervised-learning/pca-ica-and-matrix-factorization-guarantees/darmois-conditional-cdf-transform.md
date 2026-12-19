# Darmois transform by successive conditional distribution functions

Let $X=(X_1,\ldots,X_n)$ be a real random vector, $n\ge 1$. Write $x_{<k}=(x_1,\ldots,x_{k-1})$. For $2\le k\le n$, let $K_k$ be a regular conditional distribution of $X_k$ given $X_{<k}$.

The Darmois (Rosenblatt) transform $g$ for this order and these versions is the map from $\mathbb R^n$ to $[0,1]^n$ given by

$$
g_1(x)=\mathbb P(X_1\le x_1),\qquad
g_k(x)=K_k(x_{<k},(-\infty,x_k])\quad(2\le k\le n).
$$

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Properties of the distribution function of a random variable](../../../../Probability/distributions/distribution-functions/properties-of-distribution-functions/distribution-function-properties.md)

## Proof depends on

None.

## Sources

- A. E. Brockwell, [*Universal Residuals: A Multivariate Transformation*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2211730/), accepted author manuscript of the paper in *Statistics & Probability Letters* 77(14) (2007), definition of $T_1$ before (1), for the coordinate formulas.
- L. Gresele, J. von Kügelgen, V. Stimper, B. Schölkopf and M. Besserve, [*Independent mechanism analysis, a new concept?*](https://proceedings.neurips.cc/paper/2021/file/edc27f139c3b4e4bb29d1cdbc45663f9-Paper.pdf), NeurIPS 2021, §2.1, Definition 2.3, (4), p. 3, for the name and the conditional density form.
