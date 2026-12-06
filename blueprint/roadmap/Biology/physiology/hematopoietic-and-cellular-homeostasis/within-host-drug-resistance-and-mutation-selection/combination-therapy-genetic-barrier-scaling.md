# Combination-therapy genetic-barrier scaling in a multi-locus cascade

When resistance to a drug combination needs several point mutations and every intermediate mutant has the same selective disadvantage $\sigma$ against the wild type, the pre-treatment frequencies of the two- and three-error mutants are approximately $2(\mu/\sigma)^2$ and $6(\mu/\sigma)^3$.

**Theorem (Ribeiro, Bonhoeffer and Nowak).** In the mutation–selection balance of a virus population before therapy, with point mutation rate $\mu$ and with all (intermediate) mutants having the same selective disadvantage $\sigma$ in comparison with the wild type, the approximate frequency of the two-error mutant is $2(\mu/\sigma)^2$ and that of the three-error mutant is $6(\mu/\sigma)^3$.

## Expansion

Derived here for an additive-cost variant, which no cited source states: each mutated locus costs $s$, so that a genotype with $k$ mutations has fitness $1 - ks$, and the equilibrium is then exact.

Consider an $n$-locus unidirectional mutation–selection system ($n \ge 1$) lumped by Hamming weight $k \in \{0, 1, \dots, n\}$ (number of mutated loci), with additive replication fitness $w_k = 1 - k s$ ($s > 0$, $n s < 1$) and per-locus forward mutation rate $\mu \in (0, s)$ (so a genotype with $k$ mutations mutates forward at total rate $(n - k)\mu$ into the $(k+1)$-mutant class). Let $x_0, x_1, \dots, x_n \ge 0$ obey the mean-fitness-normalized ODE system with $\bar{\phi}(x) = \sum_{k=0}^n w_k x_k / \sum_{k=0}^n x_k$:

$$\dot{x}_0 = (1 - n\mu - \bar{\phi})\,x_0,$$

$$\dot{x}_k = \bigl(1 - k s - (n - k)\mu - \bar{\phi}\bigr)\,x_k + (n - k + 1)\mu\,x_{k-1} \qquad (1 \le k \le n).$$

Then there is a unique strictly positive normalized steady-state frequency vector $f^* = (f_0^*, \dots, f_n^*)$ with $\sum_{k=0}^n f_k^* = 1$ (corresponding to eigenvalue $\bar{\phi}^* = 1 - n\mu$), given for every $k = 0, 1, \dots, n$ by the exact binomial distribution

$$\frac{f_k^*}{f_0^*} = \binom{n}{k}\Bigl(\frac{\mu}{s - \mu}\Bigr)^k, \qquad f_k^* = \binom{n}{k}\Bigl(\frac{\mu}{s}\Bigr)^k\Bigl(1 - \frac{\mu}{s}\Bigr)^{n - k}.$$

In particular, the equilibrium pre-existing frequency of the $n$-fold multi-drug resistant class is exactly

$$f_n^* = \Bigl(\frac{\mu}{s}\Bigr)^n.$$

Setting $\dot{x}_0 = 0$ with $x_0^* > 0$ uniquely fixes $\bar{\phi}^* = 1 - n\mu$. Substituting $\bar{\phi}^* = 1 - n\mu$ into $\dot{x}_k = 0$ for each $k = 1, \dots, n$ gives

$$\bigl(k s - k\mu\bigr)\,x_k^* = (n - k + 1)\mu\,x_{k-1}^* \iff x_k^* = \frac{n - k + 1}{k}\,\frac{\mu}{s - \mu}\,x_{k-1}^*,$$

since $s - \mu > 0$. Telescoping from $k = 1$ yields $x_k^* / x_0^* = \binom{n}{k}(\mu / (s - \mu))^k$ for all $k = 0, \dots, n$. By the binomial theorem, the normalizing sum is

$$\sum_{k=0}^n \frac{x_k^*}{x_0^*} = \Bigl(1 + \frac{\mu}{s - \mu}\Bigr)^n = \Bigl(\frac{s}{s - \mu}\Bigr)^n,$$

so dividing $x_k^* / x_0^*$ by $(s/(s - \mu))^n$ gives $f_k^* = \binom{n}{k}(\mu/s)^k(1 - \mu/s)^{n-k}$ and $f_n^* = (\mu/s)^n$.

## Remarks

This deterministic pre-existing frequency scaling complements stochastic dual-therapy eradication analyses such as [eradication probability of simultaneous dual therapy](../../../cancer-genomics/controllability-of-adaptive-cancer-therapy/evolution-of-drug-resistance/resistance-to-combination-targeted-therapy/eradication-probability-of-simultaneous-dual-therapy.md).

## Depends on

- [Pre-treatment mutation–selection balance of resistant mutants](pretreatment-mutation-selection-equilibrium-mutant-frequency.md)

## Proof depends on

- [Pre-treatment mutation–selection balance of resistant mutants](pretreatment-mutation-selection-equilibrium-mutant-frequency.md)

## Sources

- R. M. Ribeiro, S. Bonhoeffer, and M. A. Nowak, "The frequency of resistant mutant virus before antiviral therapy", *AIDS* 12(5) (1998), 461–465 (approximate frequencies of multi-error mutants, as reported in the next source), <https://doi.org/10.1097/00002030-199805000-00006>.
- S. Bonhoeffer, R. M. May, G. M. Shaw, and M. A. Nowak, "Virus dynamics and drug therapy", *Proceedings of the National Academy of Sciences USA* 94(13) (1997), 6971–6976 (the frequencies $2(\mu/\sigma)^2$ and $6(\mu/\sigma)^3$, citing Ribeiro, Bonhoeffer and Nowak), <https://doi.org/10.1073/pnas.94.13.6971>.
- R. M. Ribeiro and S. Bonhoeffer, "Production of resistant HIV mutants during antiretroviral therapy", *Proceedings of the National Academy of Sciences USA* 97(14) (2000), 7681–7686 (equal selective disadvantage of all mutants), <https://doi.org/10.1073/pnas.97.14.7681>.
- M. A. Nowak and R. M. May, *Virus Dynamics: Mathematical Principles of Immunology and Virology*, Oxford University Press (2000), Chapter 8 (combination therapy and multi-mutation genetic barriers), <https://www.worldcat.org/oclc/44693622>.
