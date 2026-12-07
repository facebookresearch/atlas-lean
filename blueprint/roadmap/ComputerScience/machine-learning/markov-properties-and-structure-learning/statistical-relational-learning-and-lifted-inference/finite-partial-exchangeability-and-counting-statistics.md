# Finite partial exchangeability and counting statistics

When every assignment in a finite level set has the same probability, its total probability can be recovered from any one assignment and the size of the set. For exchangeable blocks, those sizes are multinomial counts.

**Definitions.** Let $X = (X_1, \dots, X_n)$ take values in finite sets $D_1 \times \dots \times D_n$, and let $T : D_1 \times \dots \times D_n \to \mathcal T$ be a map to a finite set. $X$ is *partially exchangeable with respect to $T$* if $T(x) = T(x')$ implies $\Pr(x) = \Pr(x')$. A *variable decomposition* partitions the variables into blocks $\mathbf X_1, \dots, \mathbf X_k$. Its *width* is the largest block size. It is *exchangeable* if all blocks have the same size $w$ and, for binary variables,

$$
\Pr(\mathbf X_1 = \mathbf x_1, \dots, \mathbf X_k = \mathbf x_k) = \Pr(\mathbf X_1 = \mathbf x_{\pi(1)}, \dots, \mathbf X_k = \mathbf x_{\pi(k)})
$$

for every permutation $\pi$ of $\{1, \dots, k\}$. Full exchangeability is the case $w = 1$.

**Theorem.**

1. *(Mixture of uniforms.)* If $X$ is partially exchangeable with respect to $T$, sum over the attained values of $T$. Let $S_t = T^{-1}(t)$ and let $U_t$ be the uniform distribution on $S_t$ for each $t$ with $S_t \ne \emptyset$. Then $\Pr = \sum_{t} \Pr(S_t)\, U_t$, and $\Pr(S_t) = |S_t| \Pr(x)$ for every $x \in S_t$.
2. *(Counting statistic.)* For an exchangeable decomposition of binary variables into $k$ blocks of width $w$, the map $T(x) = (c_b)_{b \in \{0,1\}^w}$ that records how many blocks take each pattern $b$ is such a statistic. There are $\binom{k + 2^w - 1}{2^w - 1}$ possible count vectors: the weak compositions of $k$ into $2^w$ parts. For fixed $w$, this is polynomial in $k$. Equivalently, the product of successive binomial choices in the proof of Theorem 4 gives the following number of labelled assignments for one count vector:

    $$|S_{(c_b)}| = \frac{k!}{\prod_{b} c_b!}.$$

**Example.** In the [Markov logic network](markov-logic-network.md) $1.3 : \mathrm{Smokes}(x) \Rightarrow \mathrm{Cancer}(x)$, $1.5 : \mathrm{Smokes}(x) \wedge \mathrm{Smokes}(y)$ over $n$ constants, the pairs $(\mathrm{Smokes}(c), \mathrm{Cancer}(c))$ form an exchangeable decomposition of width $2$. The weight of a world depends only on the number $s$ of smokers and on how many of them have cancer. Counting groundings over ordered pairs, with $x = y$ allowed, gives $n_2 = s^2$.

**Proof.** Within a nonempty level set $S_t$, all assignments have the same probability. Adding those probabilities gives the mass of $S_t$; mixing the uniform distributions with these masses recovers the original probability of every assignment, including on sets of mass zero.

For blocks, fix an ordering of the variables within each block, so its value is a word of length $w$. A permutation exchanges whole blocks, not coordinates within a word. If two assignments have the same histogram, match the positions carrying each word in the first assignment bijectively to the positions carrying that word in the second. These disjoint matches give a permutation of all $k$ positions. Conversely a block permutation preserves the histogram. Thus equal counts give equal probabilities without assuming independence of blocks. Count vectors are the weak compositions of $k$ into $2^w$ parts. For a particular vector, permuting $k$ labelled positions gives $k!$ arrangements before dividing out the $c_b!$ permutations of identical blocks of each pattern $b$; absent patterns contribute $0!=1$. The number of count vectors alone gives no algorithm to evaluate their probabilities.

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

- M. Niepert and G. Van den Broeck, "Tractability through exchangeability: a new perspective on efficient probabilistic inference", *Proceedings of the AAAI Conference on Artificial Intelligence* 28(1) (2014), [doi:10.1609/aaai.v28i1.9073](https://doi.org/10.1609/aaai.v28i1.9073); locators in [arXiv:1401.1247](https://arxiv.org/abs/1401.1247). Definition 3 and Theorem 1 (partial exchangeability and the finite mixture); Definitions 4 and 6 (variable decompositions and exchangeability); §4, proof of Theorem 4 (product of binomial coefficients), and the “Markov Logic Case Study” following it (the network and its four smoker/cancer groups).
- P. Diaconis and D. Freedman, "De Finetti's generalizations of exchangeability", in R. C. Jeffrey (ed.), *Studies in Inductive Logic and Probability*, Vol. II, University of California Press, 1980. Partial exchangeability with respect to a statistic and the mixture-of-uniforms representation (attribution for Theorem 1 of Niepert and Van den Broeck, cited as Diaconis and Freedman 1980a).
