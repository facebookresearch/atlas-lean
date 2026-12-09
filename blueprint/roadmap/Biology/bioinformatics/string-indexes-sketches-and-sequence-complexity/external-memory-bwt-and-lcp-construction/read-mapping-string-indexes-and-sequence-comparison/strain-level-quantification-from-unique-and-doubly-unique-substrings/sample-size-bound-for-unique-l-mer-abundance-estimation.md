# Sample-size bound for unique-$L$-mer abundance estimation

Let a sample contain distinct genomes $s_1,\dots,s_a$ of a finite collection of reference genomes, with abundances $p_1,\dots,p_a > 0$. The $L$-mers of a genome are its words of length $L$ at its successive positions, counted with multiplicity, and an $L$-mer of $s_i$ is unique if it occurs in no other reference genome. Let $n_i^L$ be the number of $L$-mers of $s_i$ and $q_i > 0$ the proportion of them that are unique. Suppose $n$ error-free reads of length $L$ are sampled independently, each the $L$-mer at a position of a sample genome, a given position of $s_i$ being chosen with probability $p_i / \sum_{i'=1}^a p_{i'}\, n_{i'}^L$, so that a read comes from $s_i$ with probability

$$p_i' = \frac{p_i\, n_i^L}{\sum_{i'=1}^a p_{i'}\, n_{i'}^L},$$

the unnormalized abundance of $s_i$. Write $c_i$ for the number of reads that contain a unique $L$-mer of $s_i$ (and are therefore assigned to $s_i$), $\hat p_i = c_i/(q_i n)$, $p'_{\min} = \min_i p'_i$ and $q_{\min} = \min_i q_i$. Then for every $\zeta \in (0,1)$:

1. with probability at least $1-\zeta$ every $s_i$ receives at least one read (is identified) if $n \ge 2\bigl((a+1) + \ln(1/\zeta)\bigr)/(p'_{\min} q_{\min})^2$;
2. for every $\epsilon > 0$, with probability at least $1-\zeta$, $\sum_i |\hat p_i - p_i'| \le \epsilon$ if $n \ge 2\bigl((a+1) + \ln(1/\zeta)\bigr)/(\epsilon\, q_{\min})^2$;
3. equivalently, for a given $n \ge 1$, with probability at least $1-\zeta$, $\sum_i |\hat p_i - p_i'| \le \sqrt{2\bigl(\ln(1/\zeta) + (a+1)\bigr)/(n\, q_{\min}^2)}$.

## Remarks

The source takes the abundances to be a distribution, the genomes being "distributed according to their abundances $p_1, \cdots, p_a > 0$" (Methods, Theorem 1), so $\sum_i p_i = 1$, with each read "sampled independently and uniformly at random from all positions on a genome $s_i$" (Theorem 1) and a read a unique $L$-mer of $s_i$ with probability $p_i n_i^L q_i / \sum_{i'} p_{i'} n_{i'}^L$ (Supplementary Note 4); the statement takes any positive abundances, see the Expansion.

The source writes the sample as a set $\mathcal A = \{s_1,\dots,s_a\}$, calls $\epsilon$ an upper bound on the $L^1$ distance and gives part (iii) for $n$ reads, dividing by $n$ (Methods, "When to use unique substrings—the error free case", the paragraph before Theorem 1 and Theorem 1), and the theorem its proofs apply holds "for any given $\epsilon > 0$" (Supplementary Note 4, Theorem 8); it leaves the distinctness of the genomes, $\epsilon > 0$ and $n \ge 1$ implicit. See the Expansion.

The source states part (i) with $p_{\min} = \min_i p_i$, the smallest true abundance, in place of $p'_{\min}$ (Theorem 1 (i)); this fails, see the Expansion. Parts (i) and (ii) of the source, and Supplementary Note 4's proof of part (i), which its proof of part (ii) follows with $\epsilon$ in place of $p_{\min}$, print the numerator of the bound as $2(a+1) + \ln(1/\zeta)$; part (iii) and its proof print it as $2(\ln(1/\zeta) + (a+1))$, the form stated here.

## Expansion

Each read falls into one of $a+1$ categories: "contains a unique $L$-mer of $s_i$" for $i = 1,\dots,a$, with probability $p_i' q_i$, or "contains no unique $L$-mer". The counts $(c_1,\dots,c_a, n - \sum c_i)$ are multinomial, and the $L^1$ concentration inequality for empirical distributions on $a+1$ cells gives $\Pr\bigl(\sum_i |c_i/n - p_i' q_i| > \delta\bigr) \le 2^{a+1}e^{-n\delta^2/2} \le e^{(a+1) - n\delta^2/2}$. Dividing the $i$-th coordinate by $q_i \ge q_{\min}$ inflates the error by at most $1/q_{\min}$, which gives parts 2 and 3; part 1 follows by asking the error to be smaller than the smallest cell probability. The bound explains why a method that relies only on unique substrings degrades on closely related strains, where $q_{\min}$ is small, and motivates the use of doubly-unique substrings.

Derived here, not stated in the source: the law of a read, the unnormalized abundances $p'_i$ and so every part of the statement depend on the abundances only through their ratios, as scaling all $p_i$ by one factor scales $\sum_{i'} p_{i'} n_{i'}^L$ by the same factor; with $\sum_i p_i = 1$ the statement is the source's.

Derived here, not stated in the source: without the three implicit conditions the statement fails. For $\epsilon < 0$ the condition of part 2 is the one for $|\epsilon|$, but an $L^1$ distance is never at most $\epsilon$, so the probability in part 2 is $0$. If a genome is listed twice, say $s_1 = s_2$ with $q_1 = 1$ and $p_1 = p_2 = 1/2$, every read contains an $L$-mer unique to that genome and is counted in both $c_1$ and $c_2$, so $c_1 = c_2 = n$, $\hat p_1 = \hat p_2 = 1$ and $p'_1 = p'_2 = 1/2$: the $L^1$ distance is $1$ for every $n$, so part 2 fails for every $\epsilon < 1$ and part 3 fails once its bound is below $1$. For $n = 0$, $\hat p_i$ and the bound of part 3 divide by $0$.

Derived here, not stated in the source: with the source's $p_{\min} = \min_i p_i$, part 1 fails. Take $a = 2$, $p_1 = p_2 = 1/2$, a genome $s_1$ with one $L$-mer and a genome $s_2$ with $99$, all of them unique, so that $q_1 = q_2 = 1$ and $p' = (1/100, 99/100)$, and $\zeta = 1/2$. Then $n = 30$ satisfies $n \ge 2\bigl((a+1) + \ln(1/\zeta)\bigr)/(p_{\min} q_{\min})^2 = 8(3 + \ln 2) \approx 29.5$, and also the source's printed $\bigl(2(a+1) + \ln(1/\zeta)\bigr)/(p_{\min} q_{\min})^2 \approx 26.8$, but $s_1$ receives no read with probability $(99/100)^{30} \approx 0.740 > 1/2$.

Derived here, not stated in the source: the bound $2^{a+1}e^{-n\delta^2/2}$ is at most $\zeta$ once $n\delta^2/2 \ge (a+1) + \ln(1/\zeta)$, since $(2/e)^{a+1} \le 1$, so the last step of Supplementary Note 4's proof of (i), $\frac{2^{a+1}}{e^{a+1}}\zeta \le \zeta$, holds with the numerator stated here; with the numerator $2(a+1) + \ln(1/\zeta)$ that this proof prints, the bound is $(2/e)^{a+1}\sqrt{\zeta}$ instead.

## Sources

- K. Zhu, A. A. Schäffer, W. Robinson, J. Xu, E. Ruppin, A. F. Ergun, Y. Ye and S. C. Sahinalp, "Strain level microbial detection and quantification with applications to single cell metagenomics", Nature Communications 13 (2022), 6430, <https://doi.org/10.1038/s41467-022-33869-7>, PMCID PMC9616933. Methods, "When to use unique substrings—the error free case": the paragraph before Theorem 1, and Theorem 1, parts (i)–(iii); Supplementary Note 4, Theorem 8 and the proof of Theorem 1.
