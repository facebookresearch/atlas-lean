# No classifier has a universal rate of convergence

No classification rule converges at a universal rate: for any rule and any sequence tending to zero, some distribution with zero Bayes risk makes the expected error exceed that sequence.

**Theorem (no universal rate).** Let $\{a_n\}$ be a sequence of positive numbers converging to zero with $1/16\ge a_1\ge a_2\ge\cdots$. For every sequence of classification rules $g_n$ on $\mathbb R^d\times\{0,1\}$ (each $g_n$ a measurable function of $x$ and $n$ labeled samples) there exists a distribution of $(X,Y)$ with $L^*=0$ (indeed $Y=f(X)$ for some measurable $f$) such that

$$
\mathbb E\,L(g_n)\ge a_n\qquad\text{for all }n\ge1.
$$

Thus every universally consistent rule converges arbitrarily slowly on some distribution, and nontrivial rates require restricting the class of distributions.

## Expansion

Follow the construction of Devroye–Györfi–Lugosi, Theorem 7.2. Fix one distribution of $X$ on countably many atoms with probabilities $p_1\ge p_2\ge\cdots$ chosen from $(a_n)$, and index labelings by a single parameter $r\in[0,1)$ through its binary digits, $f_r(j)=b_j(r)$. For $R$ uniform, the digits are i.i.d. fair bits, so on every atom not seen in the sample the rule errs with conditional probability $1/2$; this gives, for each $n$, a lower bound on $\mathbb E_R\,\mathbb E L_n(R)$ in terms of the unseen mass $\sum_jp_j(1-p_j)^n$, which the choice of $(p_j)$ makes at least a fixed multiple of $a_n$. Because all sample sizes share the same distribution of $X$ and the same parametrized family of labelings, the averaged bounds for different $n$ concern one random object $R$; the proof of Theorem 7.2 in the source then extracts a single value $r$ (hence a single measurable $f$) satisfying the inequality simultaneously for all $n$.

## Depends on

- [No free lunch, averaged over all targets](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/no-free-lunch-averaging-over-targets-on-a-finite/nfl-average.md)

## Proof depends on

- [No free lunch, averaged over all targets](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/no-free-lunch-averaging-over-targets-on-a-finite/nfl-average.md)

## Sources

- L. Devroye, *Any discrimination rule can have an arbitrarily bad probability of error for finite sample size*, IEEE Transactions on Pattern Analysis and Machine Intelligence 4(2) (1982), main theorem. <https://doi.org/10.1109/TPAMI.1982.4767222>
- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 7 (Theorem 7.2 and its proof). <https://doi.org/10.1007/978-1-4612-0711-5>
