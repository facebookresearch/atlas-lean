# Founders' genome share when advantage reaches b

This page concerns a biparental Moran population in which a Mendelian allele lowers the death weight of its carriers, initially carried by a fraction $a$ of individuals. It asks how much genome descends from those initially advantaged ancestors, in the large-population limit, when the advantaged fraction first reaches a level $b$.

**Model.** $N$ haploid hermaphroditic individuals. At each step two parents (mother and father) are drawn uniformly with replacement and produce one offspring, which replaces an individual chosen with probability proportional to its death weight: $1$ for advantaged individuals and $1 + s$ ($s > 0$) for others. At every locus the offspring inherits the allele of a uniformly chosen parent; the advantage is the mother's allele at the selected locus. Initially $Y_0 = \lfloor aN \rfloor$ individuals are advantaged. Given the pedigree, $W_n(i, j)$ is the probability that a gene of individual $i$ at time $n$ (after $n$ steps) at an unlinked locus descends from ancestor $j$ at time $0$. Let $\mathcal Y_n$ be the set and $Y_n$ the number of advantaged individuals at time $n$, and

$$U_n = \sum_{l \in \mathcal Y_n}\sum_{l' \in \mathcal Y_0} W_n(l, l')$$

the genome mass from initially advantaged ancestors carried by advantaged individuals. Let $T_k$ be the first time $n$ with $Y_n = k$.

**Theorem.** Let $a \in (0,1)$ and $Y_0 = \lfloor aN \rfloor$. Then for $a < b < 1$, at the hitting time $T_{\lfloor bN \rfloor}$ of $\lfloor bN \rfloor$ advantaged individuals,
$$\frac{U_{T_{\lfloor bN\rfloor}}}{N} \to b\,\frac{a^{\frac{1+s}{2s}}}{(1-a)^{\frac{1}{2s}}}\left[\frac{(1-b)^{\frac{1}{2s}}}{b^{\frac{1+s}{2s}}} + \int_a^b \frac{(1-x)^{\frac{1}{2s}}}{x^{\frac{1+s}{2s}}}\Bigl(\frac12 + \frac{1}{2s}\frac{1}{1-x}\Bigr) dx\right]$$
in probability as $N \to \infty$.

The source proves this only for $b < 1$; it conjectures that the limit also holds at $b = 1$ (the fixation time), which would need a finer study of the variance of $U_n$, and does not prove it.

## Proof idea

Advantaged individuals transmit their whole genome, not only the selected allele, so the founders' share exceeds their initial frequency, with the excess decreasing in the fraction $a$ and increasing in $s$.

## Sources

- C. Coron and Y. Le Jan, "Genetic contribution of advantaged ancestors in the biparental Moran model–finite selection", Journal of Applied Probability (2026), 1–18, <https://doi.org/10.1017/jpr.2026.10137>. Numbering as in the preprint arXiv:2502.01178v3, <https://arxiv.org/abs/2502.01178v3>: Corollary 1.2 and the remark after it.
