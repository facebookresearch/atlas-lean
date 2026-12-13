# McFadden's conditional logit and extreme-value random utility equivalence theorem

**Theorem (McFadden; Yellott).** Consider an additive random utility model $U_j = V_j + \varepsilon_j$, $j = 1, \dots, J$, in which $\varepsilon_1, \dots, \varepsilon_J$ are independent, each with the Gumbel law of location $0$ and scale $1$, $\Pr(\varepsilon_j \le x) = \exp(-e^{-x})$. Let $I(V) = \log \sum_{k=1}^{J} e^{V_k}$. Then for every $V \in \mathbb{R}^J$ items 1 to 3 hold, and item 4 gives the converse:

1. **Logit choice probabilities.** For every choice set $C \subseteq \{1, \dots, J\}$ with at least two elements,

    $$
    P_j(V; C) = \frac{e^{V_j}}{\sum_{k \in C} e^{V_k}}, \qquad j \in C .
    $$

    In particular $P_j(V) = e^{V_j} / \sum_{k=1}^{J} e^{V_k}$; with $V_j = x_j^\top\beta$ for attribute vectors $x_j \in \mathbb{R}^d$ and a parameter $\beta \in \mathbb{R}^d$ the model reproduces the conditional logit probabilities, and since $P_j(V; C) / P_k(V; C) = e^{V_j - V_k}$ the model satisfies independence of irrelevant alternatives.

2. **Distribution of the maximum.** The maximum utility $U^{\star} = \max_j U_j$ has the Gumbel law of location $I(V)$ and scale $1$:

    $$
    \Pr(U^{\star} \le x) = \exp\!\left(-e^{-(x - I(V))}\right), \qquad \mathbb{E}[U^{\star}] = \log\sum_{k=1}^{J} e^{V_k} + \gamma ,
    $$

    where $\gamma$ is the Euler–Mascheroni constant; hence $\partial\,\mathbb{E}[U^{\star}] / \partial V_j = P_j(V)$.

3. **Independence of choice and maximum.** For each $j$ the event that $j$ is chosen is independent of $U^{\star}$:

    $$
    \Pr\big(j \text{ chosen},\ U^{\star} \le x\big) = P_j(V)\,\Pr(U^{\star} \le x), \qquad x \in \mathbb{R}.
    $$

4. **Converse.** If $\varepsilon_1, \dots, \varepsilon_J$ are independent and identically distributed with a continuous distribution, $J \ge 3$, and the choice probabilities take the conditional logit form $P_j(V) = e^{V_j} / \sum_{k=1}^{J} e^{V_k}$ for all $V \in \mathbb{R}^J$, then each $\varepsilon_j$ has the Gumbel law of scale $1$ and some location $\eta \in \mathbb{R}$, $\Pr(\varepsilon_j \le x) = \exp(-e^{-(x - \eta)})$.

## Depends on

- [Additive random utility discrete choice model](additive-random-utility-discrete-choice-model.md)
- [Independence of irrelevant alternatives](independence-of-irrelevant-alternatives.md)
- [Gumbel CDF](../../../Probability/distributions/continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md)

## Proof depends on

- [Logit choice probabilities from Gumbel shocks](../../general-equilibrium/production-networks/degrees-of-endogenous-production-networks/logit-choice-probabilities-from-gumbel-shocks.md)

## Expansion

**Item 1.** This is the scale-one case $\sigma = 1$ of the theorem on logit choice probabilities from Gumbel shocks, applied with $K = C$ and $v_k = V_k$. The odds $e^{V_j - V_k}$ depend only on $V_j$ and $V_k$, which is independence of irrelevant alternatives.

**Items 2 and 3.** Write $F(x) = \exp(-e^{-x})$ and $f(x) = e^{-x}F(x)$. Conditioning on $\varepsilon_j = \varepsilon$, alternative $j$ is chosen exactly when $\varepsilon_k \lt V_j - V_k + \varepsilon$ for all $k \ne j$, so by independence

$$
\Pr\big(j \text{ chosen},\ \varepsilon_j \le c\big) = \int_{-\infty}^{c} f(\varepsilon)\prod_{k \ne j} F(V_j - V_k + \varepsilon)\,\mathrm{d}\varepsilon = \int_{-\infty}^{c} e^{-\varepsilon}\exp\!\left(-T_j e^{-\varepsilon}\right)\mathrm{d}\varepsilon ,
$$

where $T_j = \sum_{k=1}^{J} e^{V_k - V_j}$. The substitution $s = e^{-\varepsilon}$ evaluates the integral as $T_j^{-1}\exp(-T_j e^{-c})$.

For item 2, independence gives $\Pr(U^{\star} \le x) = \prod_k F(x - V_k) = \exp\big(-e^{-x}\sum_k e^{V_k}\big) = \exp\big(-e^{-(x - I(V))}\big)$, a Gumbel law of location $I(V)$, whose mean is $I(V) + \gamma$ because the standard Gumbel law has mean $\gamma$; differentiating $I(V)$ gives $P_j$.

For item 3, on the event that $j$ is chosen, $U^{\star} = V_j + \varepsilon_j$, so $\{j \text{ chosen},\ U^{\star} \le x\} = \{j \text{ chosen},\ \varepsilon_j \le x - V_j\}$. The formula above with $c = x - V_j$ gives $T_j^{-1}\exp\big(-T_j e^{V_j}e^{-x}\big) = P_j \exp\big(-e^{-x}\sum_k e^{V_k}\big) = P_j\Pr(U^{\star} \le x)$.

**Item 4.** This is the part a proof must still supply. Write $G$ for the common distribution function. Letting all but two or three systematic utilities tend to $-\infty$ reduces the logit form to statements about a few alternatives; a proof must show that the logit form forces $\max(\varepsilon_2 + a, \varepsilon_3 + b)$ and $\varepsilon_2 + \log(e^a + e^b)$ to have the same law for all $a, b \in \mathbb{R}$, by comparing the laws of $\varepsilon_1$ minus each of them, which requires removing the common noise $\varepsilon_1$. This is possible because its characteristic function has no zeros: the binary logit form makes $\varepsilon_1 - \varepsilon_2$ logistic, and the characteristic function of that law, the squared modulus of the one of $\varepsilon_1$, vanishes nowhere. This yields the functional equation $G(x - a)\,G(x - b) = G(x - \log(e^a + e^b))$, and a proof must show that its only solutions that are continuous distribution functions are $G(x) = \exp(-e^{-(x - \eta)})$. Two alternatives do not suffice: the logit form for $J = 2$ only fixes the logistic law of $\varepsilon_1 - \varepsilon_2$.

**Intended sub-pages.** Item 1 is covered by the existing page on logit choice probabilities from Gumbel shocks. The remaining pages are *Maximum of independent Gumbel utilities* and *Mean of the standard Gumbel law* (item 2), *Independence of the chosen alternative and the maximum utility* (item 3), and *Yellott's converse for three or more alternatives* (item 4).

## Remarks

- McFadden (1974) shows that the conditional logit log-likelihood $\sum_i \sum_j d_{ij}\log P_{ij}(\beta)$ is globally concave in $\beta$ when the systematic utilities are linear in $\beta$.

## Sources

- Daniel McFadden, *Conditional logit analysis of qualitative choice behavior*, in P. Zarembka (ed.), *Frontiers in Econometrics*, Academic Press, 1974, pp. 105–142.
- Daniel McFadden, *Econometric analysis of qualitative response models*, in Z. Griliches and M. D. Intriligator (eds.), *Handbook of Econometrics*, Vol. 2, Ch. 24, 1984, [doi:10.1016/s1573-4412(84)02016-x](https://doi.org/10.1016/s1573-4412(84)02016-x).
- Daniel McFadden, *Economic Choices*, *The American Economic Review* 91(3):351–378, 2001, [doi:10.1257/aer.91.3.351](https://doi.org/10.1257/aer.91.3.351).
- John I. Yellott, Jr., *The relationship between Luce's Choice Axiom, Thurstone's Theory of Comparative Judgment, and the double exponential distribution*, *Journal of Mathematical Psychology* 15(2):109–144, 1977, [doi:10.1016/0022-2496(77)90026-8](https://doi.org/10.1016/0022-2496(77)90026-8).
