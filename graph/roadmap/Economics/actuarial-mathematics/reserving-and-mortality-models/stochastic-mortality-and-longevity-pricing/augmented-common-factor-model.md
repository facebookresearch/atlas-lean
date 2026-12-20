# Augmented common factor model for coherent mortality forecasts

For a group of populations $i = 1, \dots, N$ with age-specific death rates $m(x, t, i)$ observed for $0 \le t \le T$, the augmented common factor model is

$$\log m(x, t, i) = a(x, i) + B(x) K(t) + b(x, i)\, k(t, i) + \varepsilon(x, t, i),$$

where $a(x, i)$ is the time average of $\log m(x, t, i)$, and the common factor $B(x)K(t)$ comes from applying the ordinary Lee–Carter method to the group as a whole: $B(x)$ and an initial $K(t)$ are the first singular component of the group's centred log death rates, after which $K(t)$ is adjusted to fit the group's average life expectancy and is modelled as a random walk with drift. The specific factor $b(x, i) k(t, i)$ is the first-order singular component of population $i$'s residual matrix $\log m(x, t, i) - a(x, i) - B(x)K(t)$; $k(t, i)$ is not adjusted to fit population $i$'s life expectancy. The specific time index is modelled as a random walk without drift or as a first-order autoregression

$$k(t, i) = c_0(i) + c_1(i)\, k(t-1, i) + \sigma_i e_i(t), \qquad e_i(t) \sim N(0, 1),$$

with $c_1(i) < 1$, rather than as the random walk with drift of the ordinary Lee–Carter method, and forecasts are

$$\log m(x, t, i) = \log m(x, T, i) + B(x)\bigl[K(t) - K(T)\bigr] + b(x, i)\bigl[k(t, i) - k(T, i)\bigr], \qquad t > T.$$

Li and Lee designed the model so that only the common factor carries a long-run trend, with the aim of coherent, that is non-divergent, forecasts for the populations of the group.

## Depends on

- [Real singular value decomposition with nonincreasing singular values](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/exists-orthogonal-group-rectangular-diag.md): the specific factor and the initial common factor are first singular components of log death-rate matrices.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- N. Li and R. Lee, "Coherent mortality forecasts for a group of populations: an extension of the Lee–Carter method", *Demography* 42(3):575–594, 2005, <https://doi.org/10.1353/dem.2005.0021>, equations (3)–(4), (6), (8) and (11), the description of the second stage of the Lee–Carter method, and the surrounding text. Read in the authors' manuscript deposited under the NIH public access policy (PubMed Central PMC1356525).
