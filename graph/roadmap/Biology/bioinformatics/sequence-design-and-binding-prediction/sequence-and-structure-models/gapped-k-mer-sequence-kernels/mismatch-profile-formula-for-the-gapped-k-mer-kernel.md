# Mismatch-profile formula for the gapped k-mer kernel

Let $\alpha$ be a finite alphabet with $b$ letters ($b = 4$ for DNA), $l,k$ nonnegative integers, respectively the word length and the number of informative positions. No $k\le l$ assumption is made unless stated; subtraction in index expressions such as $l-k$ and $l-m$ is truncated at zero. Let $K$ be the [gkm-kernel](gapped-k-mer-kernel-and-mismatch-profile.md) of gapped $k$-mers of word length $l$ with $k$ informative positions and $f(S)$ the feature vector of a sequence $S$, and for sequences $S_1$ and $S_2$ let $u^{(1)}_1, \dots, u^{(1)}_{n_1}$ and $u^{(2)}_1, \dots, u^{(2)}_{n_2}$ be their full $l$-mers, $n_1=\max(\mathrm{length}(S_1)+1-l,0)$ and likewise $n_2$. The number of mismatches of two $l$-mers is their Hamming distance, and division follows the convention $x/0 = 0$. Then:

1. there are $\binom{l}{k} b^k$ gapped $k$-mers;
2. $0 \le K(S_1, S_2) \le 1$ for all sequences $S_1, S_2$;
3. if $k \le l$, then $K(S, S) = 1$ if and only if $S$ has at least $l$ letters;
4. two $l$-mers $u, v$ with exactly $m$ mismatches have exactly $h_m = \binom{l - m}{k}$ gapped $k$-mers in common, and $\binom{l - m}{k} = 0$ when $l - m < k$;
5. **(mismatch-profile formula)** for all sequences $S_1, S_2$,

$$\langle f(S_1), f(S_2) \rangle = \sum_{i=1}^{n_1} \sum_{j=1}^{n_2} h\big(u^{(1)}_i, u^{(2)}_j\big) = \sum_{m=0}^{l-k} N_m(S_1, S_2) \binom{l - m}{k},$$

   where $h(u, v)$ is the number of gapped $k$-mers common to two $l$-mers $u$ and $v$, and the **mismatch profile** $N_m(S_1, S_2)$ is the number of pairs $(i, j)$ such that $u^{(1)}_i$ and $u^{(2)}_j$ have exactly $m$ mismatches;
6. $K$ is a positive-definite kernel: each of its kernel matrices is positive semidefinite;
7. evaluation needs only the pairs of $l$-mers: charging one operation for the mismatch count of each pair $(i, j)$ and nothing for the rest, the computation that runs over all pairs, skips those with more than $l - k$ mismatches and adds $\binom{l - m}{k}$ for the others returns $\langle f(S_1), f(S_2) \rangle$ with exactly $n_1 n_2$ operations; a pair with $l - k < m \le l$ mismatches contributes $\binom{l-m}{k} = 0$;
8. the coefficients decrease in $m$: $m \mapsto \binom{l - m}{k}$ is nonincreasing, and strictly decreasing on $0 \le m \le l - k + 1$ when $1 \le k \le l$; and $\binom{l - m}{k} > 0$ for $m \le l - k$ when $k \le l$;
9. for $k = l$, $h_0 = 1$ and $h_m = 0$ for $1 \le m \le l$, and $K$ is the normalized contiguous $l$-spectrum kernel, $K(S_1, S_2) = \langle \Phi(S_1), \Phi(S_2) \rangle / \sqrt{\langle \Phi(S_1), \Phi(S_1) \rangle \langle \Phi(S_2), \Phi(S_2) \rangle}$, where $\Phi(S)$ gives each word of $\alpha^l$ its number of occurrences among the full $l$-mers of $S$; both sides are $0$ when $S_1$ or $S_2$ has fewer than $l$ letters.

## Sources

- M. Ghandi, D. Lee, M. Mohammad-Noori and M. A. Beer, "Enhanced regulatory sequence prediction using gapped k-mer features", PLoS Computational Biology 10 (2014), e1003711, Results, "Calculation of sequence similarity score using gapped k-mers": the count of gapped $k$-mers for DNA before Eq. (1), the sentence after Eq. (1), the paragraph before Eq. (2), Eqs. (2)–(4) with the clause after Eq. (2) that counts the full $l$-mers, and the second paragraph after Eq. (4), on the cost of evaluating the kernel function directly, one pair after another, on all pairs of training sequences, <https://doi.org/10.1371/journal.pcbi.1003711> (PMC4102394). The source states item 1 for DNA, item 2 and $K(S, S) = 1$, and items 4 and 5; the equivalence in item 3, the cost model of item 7 and items 6, 8 and 9 are derived here.
