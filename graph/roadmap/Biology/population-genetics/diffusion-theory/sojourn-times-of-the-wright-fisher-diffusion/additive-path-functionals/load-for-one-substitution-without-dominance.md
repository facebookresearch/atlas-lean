# Load for one gene substitution without dominance

Let $s > 0$, $N_e > 0$, $S = N_e s$, $h = 1/2$ and $0 < p \le 1$. Then the fixation probability is $u(p) = (1 - e^{-2Sp})/(1 - e^{-2S})$, and the [load for one gene substitution](substitutional-load-of-a-gene-substitution.md) is

$$L(p) = 2\Bigl\{\Bigl(\frac{1}{u(p)} - 1\Bigr)\int_0^{2Sp}\frac{e^y - 1}{y}\, dy - e^{-2S}\int_{2Sp}^{2S}\frac{e^y}{y}\, dy + \ln\frac1p\Bigr\}.$$

At $p = 1$ each of the three terms is $0$, so $L(1) = 0$.

## Remarks

The source's claims beyond the statement above. For a haploid population in which $A_1$ has selective advantage $s$ over $A_2$, the load for one gene substitution is the same expression without the factor $2$ (Kimura and Maruyama 1969, §2, (2.11), p. 104; Kimura and Crow 1969, §5, (5.1) and (5.2), pp. 136–137); here instead $s$ is the advantage of $A_1A_1$ over $A_2A_2$ (Kimura and Maruyama, §3, p. 107). The two integrals are $\mathrm{Ei}(2Sp) - \ln(2Sp) - \gamma$ and $\mathrm{Ei}(2S) - \mathrm{Ei}(2Sp)$, with Euler's constant $\gamma$ and the exponential integral $\mathrm{Ei}$ (p. 104). In the haploid case the load is approximately Haldane's $\ln(1/p)$ when $2S$ and $2Sp$ are both large, approximately $1 + \ln(1/p)$ when $2S$ is large and $2Sp$ small, the extra unit coming from the mutants lost on the way, and much smaller than $\ln(1/p)$ when $2S$ and $2Sp$ are both small (pp. 104–105, (2.12) and (2.13)). Kimura and Crow obtain the total load $7.85$ from the haploid formula for $N_e = 10^4$, $s = 0.01$, $p = 10^{-3}$, and give $10.20$ for $p = 10^{-4}$ (§5, p. 137). Monte Carlo experiments agree with the haploid formula (Kimura and Maruyama, §4).

Other pages state related results: the deterministic total is the [cost of a gene substitution under haploid selection](../../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/cost-of-a-gene-substitution-under-haploid-selection.md).

## Depends on

- [Expected total substitutional load and load for one gene substitution](substitutional-load-of-a-gene-substitution.md)

## Proof depends on

- [The expected total substitutional load solves a boundary-value problem](total-substitutional-load-boundary-value-problem.md)

## Sources

- M. Kimura and T. Maruyama, The substitutional load in a finite population, *Heredity* 24 (1969), 101–114, <https://doi.org/10.1038/hdy.1969.10>: §3, (3.11) and (3.12) and the paragraph after them, p. 107; for the haploid case §2, (2.11)–(2.13), pp. 104–105, and §4.
- M. Kimura and J. F. Crow, Natural selection and gene substitution, *Genet. Res.* 13 (1969), 127–141, <https://doi.org/10.1017/S0016672300002846>: for the haploid case §5, (5.1)–(5.4), pp. 136–137.
