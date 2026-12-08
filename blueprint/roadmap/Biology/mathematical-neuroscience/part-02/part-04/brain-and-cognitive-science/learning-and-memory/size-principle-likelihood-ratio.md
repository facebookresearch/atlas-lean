# Size principle: likelihood ratios under strong and weak sampling

Two hypotheses can cover exactly the same observed examples but assign them different likelihoods. Under uniform sampling from the true hypothesis, the smaller hypothesis assigns more mass to each positive example.

**Theorem (Tenenbaum and Griffiths 2001).** In the setting of the [Bayesian generalization function](bayesian-generalization-function.md), let $X=(x_1,\ldots,x_n)$ be an ordered sample of $n\ge1$ positive examples and let $h_0, h_1 \in \mathcal{H}$ both contain every $x_i$, with $0 < \lvert h_0 \rvert, \lvert h_1 \rvert < \infty$.

1. Under strong sampling,

    $$
    \frac{p(X \mid h_1)}{p(X \mid h_0)} = \Bigl(\frac{\lvert h_0 \rvert}{\lvert h_1 \rvert}\Bigr)^{n}.
    $$

2. Under weak sampling, $p(X \mid h_1) / p(X \mid h_0) = 1$ for every $n$.
3. Separately, when the observations are points on the real line, using uniform densities with respect to length, if $h_0$ is an interval of length $\lvert h_0 \rvert$ and $h_1$ an interval of length $\lvert h_1 \rvert = \lvert h_0 \rvert + d$ with $d > 0$, then under strong sampling the ratio is

    $$
    L = \Bigl(\frac{1}{1 + d/\lvert h_0 \rvert}\Bigr)^{n},
    $$

    which is less than $1$, increases with $\lvert h_0 \rvert$ when $d$ and $n$ are fixed, and tends to $0$ as $n \to \infty$.

When the evidence is positive and $p(h_0)>0$, $p(h_1 \mid X) / p(h_0 \mid X)$ equals the likelihood ratio times the prior ratio $p(h_1)/p(h_0)$, by Bayes' rule.

## Proof

Under strong sampling, $p(X \mid h) = \lvert h \rvert^{-n}$ for each $h$ containing all examples, so the ratio is $\lvert h_1 \rvert^{-n} / \lvert h_0 \rvert^{-n}$. Under weak sampling both positive-label likelihood factors equal $1$. Part 3 substitutes $\lvert h_0 \rvert / \lvert h_1 \rvert = 1/(1 + d/\lvert h_0 \rvert)$. That base lies in $(0,1)$ and increases with $\lvert h_0 \rvert$, and its $n$-th power tends to $0$. The posterior ratio follows because the normalizing constant cancels.

Compare the [pragmatic speaker](../language/rsa-speaker-size-principle.md): the concept likelihood normalizes over objects in a hypothesis, whereas a speaker chooses among utterances that could refer to an object.

## Worked example

Intervals: let $n$ examples, including $52$ and $60$ when $n \ge 2$, lie in $h_0 = [52, 60]$, so $\lvert h_0 \rvert = 8$, and let $h_1 = [50, 62]$, so $d = 4$. Then $L = 2/3$ for $n = 1$ and $L = (2/3)^4 = 16/81 \approx 0.198$ for $n = 4$. Four examples in the same range make the broader interval about five times less likely relative to the tight one.

Numbers from 1 to 100: with examples $X=(16,8,2,64)$, compare $h_0 = \{2, 4, 8, 16, 32, 64\}$ with the $50$ even numbers $h_1$. Both contain $X$, and the strong-sampling ratio is $p(X \mid h_0)/p(X \mid h_1) = (50/6)^4 \approx 4823$. Under weak sampling the ratio is $1$, and only the priors separate the two hypotheses.

## Depends on

- [Bayesian generalization function](bayesian-generalization-function.md)

## Proof depends on

- [Bayesian generalization function](bayesian-generalization-function.md)

## Sources

- J. B. Tenenbaum and T. L. Griffiths, "Generalization, similarity, and Bayesian inference", *Behavioral and Brain Sciences* 24(4) (2001), 629–640. Section 2.3: weak and strong sampling, Eqs. (4)–(5), and the name "size principle". Section 3.2: independence, Eq. (6); multi-example likelihood, Eq. (7); the interval comparison with $\lvert h_1 \rvert = \lvert h_0 \rvert + d$ and the likelihood ratio, Eq. (8), with the remarks that $L < 1$, that $L$ increases with $\lvert h_0 \rvert$, and that $L$ approaches $0$ as $n$ grows; and the remark that under weak sampling $L = 1$ always. The number-game hypotheses are illustrations modeled on the subsets listed in the caption of Figure 5 (even numbers, powers of a small number). The numbers in the worked example are illustrations computed from Eqs. (7)–(8).

- [Source text or publication record](https://pubmed.ncbi.nlm.nih.gov/12048947/).
