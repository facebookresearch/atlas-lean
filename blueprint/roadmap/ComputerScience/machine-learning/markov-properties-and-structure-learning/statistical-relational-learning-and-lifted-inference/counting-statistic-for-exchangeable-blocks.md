# Counting statistic for exchangeable blocks

This page concerns binary variables split into blocks of equal size, whose joint distribution does not change when whole blocks are permuted. It asks which statistic records such a distribution, how many values that statistic can take, and how many assignments share each value.

**Definitions.** Let $X = (X_1, \dots, X_n)$ be binary variables, taking values in $\{0,1\}^n$, with joint distribution $\Pr$, and write $\Pr(x)$ for $\Pr(X = x)$. For a map $T : \{0,1\}^n \to \mathcal T$ to a finite set, $X$ is *partially exchangeable with respect to $T$* if $T(x) = T(x')$ implies $\Pr(x) = \Pr(x')$. For a value $t$, $S_t = T^{-1}(t)$ is its level set, and $|S_t|$ is the number of assignments in it. A *variable decomposition* partitions the variables into blocks $\mathbf X_1, \dots, \mathbf X_k$. Its *width* is the largest block size. Write $\mathbf x_i$ for the value of block $\mathbf X_i$. The decomposition is *exchangeable* if all blocks have the same size $w$ and, for binary variables,

$$
\Pr(\mathbf X_1 = \mathbf x_1, \dots, \mathbf X_k = \mathbf x_k) = \Pr(\mathbf X_1 = \mathbf x_{\pi(1)}, \dots, \mathbf X_k = \mathbf x_{\pi(k)})
$$

for every permutation $\pi$ of $\{1, \dots, k\}$. Fix an ordering of the variables within each block, so the value of a block is a word $b \in \{0,1\}^w$, its *pattern*. For each pattern $b$, $c_b$ is the number of blocks whose value is $b$. A *weak composition* of $k$ into $2^w$ parts is a tuple of $2^w$ nonnegative integers whose sum is $k$.

**Theorem.** For an exchangeable decomposition of binary variables into $k$ blocks of width $w$, the map $T(x) = (c_b)_{b \in \{0,1\}^w}$ that records how many blocks take each pattern $b$ is such a statistic, that is, a statistic with respect to which $X$ is partially exchangeable. There are $\binom{k + 2^w - 1}{2^w - 1}$ possible count vectors: the weak compositions of $k$ into $2^w$ parts. For fixed $w$, this is polynomial in $k$. The product of successive binomial choices gives the following number of labelled assignments for one count vector:

$$|S_{(c_b)}| = \frac{k!}{\prod_{b} c_b!}.$$

**Example.** In the [Markov logic network](markov-logic-network.md) $1.3 : \mathrm{Smokes}(x) \Rightarrow \mathrm{Cancer}(x)$, $1.5 : \mathrm{Smokes}(x) \wedge \mathrm{Smokes}(y)$ over $n$ constants (so $2n$ variables in $k = n$ blocks), the pairs $(\mathrm{Smokes}(c), \mathrm{Cancer}(c))$ form an exchangeable decomposition of width $2$. The weight of a world depends only on the number $s$ of smokers and on how many of them have cancer. Counting the true groundings of the second formula over ordered pairs, with $x = y$ allowed, gives their number $n_2 = s^2$.

**Proof.** Fix an ordering of the variables within each block, so its value is a word of length $w$. A permutation exchanges whole blocks, not coordinates within a word. If two assignments have the same histogram, match the positions carrying each word in the first assignment bijectively to the positions carrying that word in the second. These disjoint matches give a permutation of all $k$ positions. Conversely a block permutation preserves the histogram. Thus equal counts give equal probabilities without assuming independence of blocks. Count vectors are the weak compositions of $k$ into $2^w$ parts. For a particular vector, permuting $k$ labelled positions gives $k!$ arrangements before dividing out the $c_b!$ permutations of identical blocks of each pattern $b$; absent patterns contribute $0!=1$. The number of count vectors alone gives no algorithm to evaluate their probabilities.

## Depends on

None.

## Proof depends on

None.

## Expansion

The case study specifies the world weights; the following closed form for their sum is derived here, not stated in that paper.

$$Z = \sum_{s=0}^{n} \binom{n}{s}\, \big(1 + e^{1.3}\big)^{s} \big(2 e^{1.3}\big)^{n-s} e^{1.5 s^2}.$$

This expression has $n + 1$ terms in place of $4^n$ labelled worlds.

In the example, first choose the $s$ smokers. At a smoking position the two possible cancer labels have weights $1$ and $e^{1.3}$; at a nonsmoking position both have weight $e^{1.3}$. The ordered smoker pairs contribute $e^{1.5s^2}$ independently of those labels. Multiplying these factors and summing over $s$ gives the displayed partition function.

## Sources

- M. Niepert and G. Van den Broeck, "Tractability through exchangeability: a new perspective on efficient probabilistic inference", *Proceedings of the AAAI Conference on Artificial Intelligence* 28(1) (2014), [doi:10.1609/aaai.v28i1.9073](https://doi.org/10.1609/aaai.v28i1.9073); locators in [arXiv:1401.1247](https://arxiv.org/abs/1401.1247). §4, proof of Theorem 4 (the counting statistic, the number of its values, and $|S_t|$ as a product of binomial coefficients).
