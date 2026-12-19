# Binomial observation law for temporal allele counts

**Definition (Bollback, York and Nielsen, Abstract and Materials and Methods, Theory, Eq. (4)).** At one diallelic locus, fix the allele to be counted. At each sampling time $t_j$, for $j=1,\ldots,k$, let $X_j$ be its population frequency, $n_j$ the number of sampled gene copies, and $Y_j$ the number of those copies carrying the allele. Under binomial sampling independently across times conditional on the population frequencies, the joint observation law at frequencies $x_j\in[0,1]$ and integer counts $0\le y_j\le n_j$ is

$$
\Pr(Y_1=y_1,\ldots,Y_k=y_k\mid X_1=x_1,\ldots,X_k=x_k)
=\prod_{j=1}^{k}\binom{n_j}{y_j}x_j^{y_j}(1-x_j)^{n_j-y_j}.
$$

Here $0^0=1$ in the binomial mass function. The independence is conditional on the frequencies, not a claim that the observed counts are independent without that conditioning.

## Sources

- J. P. Bollback, T. L. York and R. Nielsen, "Estimation of $2N_e s$ from temporal allele frequency data", Genetics 179 (2008), 497–502, <https://doi.org/10.1534/genetics.107.085019>. Abstract (independent binomial sampling at each time point); Materials and Methods, Theory, Eq. (4) (binomial emission).
