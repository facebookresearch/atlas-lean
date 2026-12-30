# Decay of linkage disequilibrium across a selective sweep

**Setting.** Consider the deterministic selection–recombination equation on three ordered biallelic sites $S=\{i_\bullet,L,R\}=\{0,1,2\}$. Site $i_\bullet$ carries beneficial allele zero with selective advantage $s>0$, and $L<R$ are neutral sites, both different from $i_\bullet$. The initial law $\nu$ is a probability law. Single crossovers occur at nonnegative rates $\varrho_i$ for $i\ne i_\bullet$.

For a crossover at $i$, let $C_i$ be its tail extending away from the selected site:

$$
C_i=\begin{cases}
\{j\in S:j\le i\},&i<i_\bullet,\\
\{j\in S:i\le j\},&i\ge i_\bullet.
\end{cases}
$$

Split the total crossover rate into

- $\varrho_{\rm s}$, the sum of rates for crossovers with exactly one of $L,R$ in $C_i$, and
- $\varrho_{\rm ns}$, the sum of rates for the remaining crossovers, which separate the intact block $\{L,R\}$ from $i_\bullet$.

If the selected site lies between the neutral ones ($i_\bullet=1$), then $\varrho_{\rm ns}=0$. The linkage disequilibrium between the neutral sites is

$$\mathrm{Cor}(\omega_t)=\omega_{\{L,R\},t}\bigl((1,1)\bigr)-\omega_{\{L\},t}(1)\,\omega_{\{R\},t}(1).$$

Let $\omega$ and $\omega^{\rm ns}$ be continuous probability-valued solutions starting from $\nu$, where $\omega^{\rm ns}$ has precisely the separating crossover rates set to zero. Both satisfy the selection–recombination equation for all $t\ge0$, using a right derivative at zero. Let $\omega^{(0)}$ be the pure-selection flow from $\nu$.

**Theorem.**

1. (Separating recombination acts multiplicatively.) For all $t\ge0$,

$$\mathrm{Cor}(\omega_t)=e^{-(\varrho_{\rm s}t)}\,\mathrm{Cor}(\omega^{\rm ns}_t).$$

2. (Limit without separating recombination.) Suppose there is a haplotype $x^{\rm mut}$ with beneficial allele zero at $i_\bullet$ and $\nu(x^{\rm mut})>0$, while $\nu(x)=0$ for every other haplotype carrying that beneficial allele. Then $\omega^{(0)}_t$ converges coordinatewise to the point mass $\delta_{x^{\rm mut}}$ as $t\to\infty$. For $\varrho_{\rm ns}=0$,

$$\lim_{t\to\infty}\mathrm{Cor}(\omega^{\rm ns}_t)=0.$$

For $\varrho_{\rm ns}>0$,

$$
\lim_{t\to\infty}\mathrm{Cor}(\omega^{\rm ns}_t)
=\int_0^\infty\varrho_{\rm ns}e^{-(\varrho_{\rm ns}\tau)}\,\omega^{(0)}_{\{L,R\},\tau}\bigl((1,1)\bigr)\,d\tau
-\Bigl(\int_0^\infty\varrho_{\rm ns}e^{-(\varrho_{\rm ns}\tau)}\,\omega^{(0)}_{\{L\},\tau}(1)\,d\tau\Bigr)
\Bigl(\int_0^\infty\varrho_{\rm ns}e^{-(\varrho_{\rm ns}\sigma)}\,\omega^{(0)}_{\{R\},\sigma}(1)\,d\sigma\Bigr).
$$

All integrals are Lebesgue integrals over positive real times.

Under the same single-background assumption, when $i_\bullet$ lies between the neutral sites, $\mathrm{Cor}(\omega_t)\to0$ as $t\to\infty$.

## Expansion

In the ancestral initiation graph the line ancestral to $\{L,R\}$ is hit at rate $\varrho_{\rm s}$ by splittings that separate $L$ from $R$. With probability $e^{-\varrho_{\rm s}t}$ no such splitting occurs, and the delivered pair has the law $\omega^{\rm ns}_t$. Otherwise the two alleles come from independent leaves and contribute no correlation. For the limit, the $\{L,R\}$ line hitchhikes with the selected site for an $\mathrm{Exp}(\varrho_{\rm ns})$ time and then detaches. Its type is therefore sampled from the pure-selection solution at that random time, which gives the integral formula. Because disequilibrium is a second-order quantity, the single-ancestry heuristic $\mathrm{Cor}(\omega^{(0)}_{1/\varrho_{\rm ns}})$ only approximates this limit.

## Remarks

The source's claims beyond the statement above. The position of the selected site affects the dynamics of the disequilibrium only through $(\varrho_{\rm s},\varrho_{\rm ns})$ (Section 4, before Lemma 4.1). When $\varrho_{\rm ns}>0$, which is possible only when the selected site lies outside the neutral sites, the correlation is expected to remain positive in the long run, and its limit $\mathrm{Cor}(\omega^{\rm ns}_\infty)$ is not monotonic in $\varrho_{\rm ns}$ (Section 4, after Lemma 4.1).

## Sources

- Frederic Alberti, Carolin Herrmann, Ellen Baake, "Selection, recombination, and the ancestral initiation graph", *Theoretical Population Biology* 142 (2021), 46–56, <https://doi.org/10.1016/j.tpb.2021.08.001>; preprint arXiv:2101.10080 (2021), Section 4, Lemma 4.1 and Proposition 4.2, <https://doi.org/10.48550/arXiv.2101.10080>.
