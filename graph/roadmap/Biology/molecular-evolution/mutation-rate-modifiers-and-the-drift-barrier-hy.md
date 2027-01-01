# Mutation-rate modifiers and the drift-barrier hypothesis

The drift-barrier hypothesis says that selection lowers the mutation rate only until the advantage of a further reduction is too small compared with random genetic drift, so that the rate that is reached depends on the population size. This page states a form of it in one explicit model.

Consider the [origination–fixation model of modifiers](origination-fixation-dynamics/mutation-rates-and-generation-time/stationary-law-of-the-mutation-rate-under-modifiers.md) with population size $N\ge2$, the mutation rates $u_k=u_0r^k$ for $0\le k\le K$, where $u_0>0$ and $r>1$, and the fitnesses $f_k=e^{-au_k}$ with $a>0$. Let $\beta=\nu_+/\nu_-$ be the ratio of the rates of modifiers that raise and that lower the mutation rate, and let $\pi$ be the stationary law. A rate $u_k$ is *most probable* if $\pi(k)$ is maximal.

1. If $\beta\le1$, then $\pi(0)>\pi(1)>\dots>\pi(K)$, so $u_0$ is the only most probable rate, for every $N$.
2. If $\beta>1$, put

    $$
    u^*=\frac{\ln\beta}{(N-1)\,a\,(r-1)} .
    $$

    If $u_0\le u^*\le u_K$, then every most probable rate $\hat u$ satisfies $u^*\le\hat u\le r\,u^*$.
3. In the situation of 2, let $\hat u>u_0$ be a most probable rate and let $s=a(\hat u-\hat u/r)$ be the logarithm of the relative fitness of a modifier that lowers it to the next value $\hat u/r$. Then $\dfrac{\ln\beta}r\le(N-1)\,s\le\ln\beta$.

So, up to the factor $r$ of one step, the most probable rate is inversely proportional to $N-1$. The scaled advantage $(N-1)s$ at which the reduction stops depends on the bias $\beta$ of the modifiers, and there is no value of it that holds in all models.

In an asexual population in which $u$ is the mean number of new deleterious mutations of an offspring, the [long-run advantage of a modifier](origination-fixation-dynamics/mutation-rates-and-generation-time/advantage-of-an-asexual-mutation-rate-modifier.md) corresponds to $a=1$.

## Depends on

- [Stationary law of the mutation rate in an origination–fixation model of modifiers](origination-fixation-dynamics/mutation-rates-and-generation-time/stationary-law-of-the-mutation-rate-under-modifiers.md)

## Proof depends on

- [Stationary law of the mutation rate in an origination–fixation model of modifiers](origination-fixation-dynamics/mutation-rates-and-generation-time/stationary-law-of-the-mutation-rate-under-modifiers.md): the formula for $\pi$

## Expansion

First find the passages of the cited articles that concern the drift-barrier hypothesis, and give their locators. The proof compares $\pi$ at neighboring values. A further page can treat the limit of a fine grid, $r\to1$, in which the bias per step tends to $1$.

## Sources

- M. Lynch, Evolution of the mutation rate, *Trends Genet.* 26 (2010), 345–352, <https://doi.org/10.1016/j.tig.2010.05.003> (not read; unverified), for the drift-barrier hypothesis.
- M. Lynch, M. S. Ackerman, J.-F. Gout, H. Long, W. Sung, W. K. Thomas and P. L. Foster, Genetic drift, selection and the evolution of the mutation rate, *Nat. Rev. Genet.* 17 (2016), 704–714, <https://doi.org/10.1038/nrg.2016.104> (not read; unverified), for modifiers and drift.
- The three assertions are derived here.
