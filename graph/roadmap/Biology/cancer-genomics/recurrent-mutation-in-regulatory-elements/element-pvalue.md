# Poisson-binomial upper-tail p-value of a regulatory element

(Corona et al. 2020). Let a
cohort of $S$ tumour samples have $n_k$ noncoding single-nucleotide variants called in sample $k$,
and let the regions of interest cover $n_{\mathrm{cov}}$ base pairs, so that sample $k$ has the
global background mutation rate per base pair $p_k = n_k / n_{\mathrm{cov}}$. The source's empirical
rate needs coverage, $n_{\mathrm{cov}} > 0$; for $n_{\mathrm{cov}} = 0$ the definition takes
$p_k = 0$, by the convention $n_k / 0 = 0$. For a regulatory element of length $n$ base pairs in
which $s$ samples carry at least one mutation, `elementPValue` is the upper tail

$$\sum_{j = s}^{S} \pi(j)$$

of the Poisson-binomial mass function $\pi$ of the vector
$\bigl(1 - (1 - p_k)^n\bigr)_{k = 0, \dots, S - 1}$. When every $p_k$ lies in $[0, 1]$, as when
$n_k \le n_{\mathrm{cov}}$ for every $k$, so does every $1 - (1 - p_k)^n$, and `elementPValue` is
the p-value of the test: the probability, under the null hypothesis that every base pair is
mutated independently at its sample's rate, that at least $s$ samples carry a mutation in the
element (`measureReal_le_ncard_eq_elementPValue`). When some $n_k > n_{\mathrm{cov}} > 0$, the
rate $p_k > 1$ cannot be the probability that a base pair is mutated, and `elementPValue` is not
guaranteed to be a probability tail. `frequentlyMutatedElements` applies the correction for
multiple testing to these values.
