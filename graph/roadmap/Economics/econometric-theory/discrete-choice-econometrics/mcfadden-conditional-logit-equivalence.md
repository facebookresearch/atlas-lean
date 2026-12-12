# McFadden's Conditional Logit and Extreme-Value Random Utility Equivalence Theorem

**Theorem (McFadden; Yellott).** Consider an additive random utility model $U_j = V_j + \varepsilon_j$, $j = 1, \dots, J$, in which $\varepsilon_1, \dots, \varepsilon_J$ are independent with the standard type I extreme value distribution $\Pr(\varepsilon_j \le x) = \exp(-e^{-x})$. Let $I(V) = \log \sum_{k=1}^{J} e^{V_k}$. Then for every $V \in \mathbb{R}^J$ items 1 to 3 hold, and item 4 gives the converse:

1. **Logit choice probabilities.**

    $$
    P_j(V) = \Pr\Big(U_j \gt U_k \text{ for all } k \ne j\Big) = \frac{e^{V_j}}{\sum_{k=1}^{J} e^{V_k}}, \qquad j = 1, \dots, J .
    $$

    In particular, with $V_j = x_j^\top\beta$ the model reproduces the conditional logit probabilities, and the ratio $P_j / P_k = e^{V_j - V_k}$ satisfies independence of irrelevant alternatives.

2. **Distribution of the maximum.** The maximum utility $U^{\star} = \max_j U_j$ has a type I extreme value distribution with location $I(V)$:

    $$
    \Pr(U^{\star} \le x) = \exp\!\left(-e^{-(x - I(V))}\right), \qquad \mathbb{E}[U^{\star}] = \log\sum_{k=1}^{J} e^{V_k} + \gamma ,
    $$

    where $\gamma$ is the Euler–Mascheroni constant; hence $\partial\,\mathbb{E}[U^{\star}] / \partial V_j = P_j(V)$.

3. **Independence of choice and maximum.** For each $j$ the event that $j$ is chosen is independent of $U^{\star}$:

    $$
    \Pr\big(j \text{ chosen},\ U^{\star} \le x\big) = P_j(V)\,\Pr(U^{\star} \le x), \qquad x \in \mathbb{R}.
    $$

4. **Converse.** If $\varepsilon_1, \dots, \varepsilon_J$ are independent and identically distributed with a continuous distribution, $J \ge 3$, and the choice probabilities take the conditional logit form $P_j(V) = e^{V_j} / \sum_{k=1}^{J} e^{V_k}$ for all $V \in \mathbb{R}^J$, then each $\varepsilon_j$ follows the type I extreme value (Gumbel) distribution up to a common location shift, $\Pr(\varepsilon_j \le x) = \exp(-e^{-(x - \eta)})$ for some $\eta \in \mathbb{R}$.

**Remark.** The conditional logit log-likelihood $\sum_i \sum_j d_{ij}\log P_{ij}(\beta)$ is globally concave in $\beta$, and strictly concave when the attribute differences $x_{ij} - x_{ik}$ span $\mathbb{R}^d$.

## Depends on

- [Additive Random Utility Discrete Choice Model](additive-random-utility-discrete-choice-model.md)

## Proof depends on

- [Additive Random Utility Discrete Choice Model](additive-random-utility-discrete-choice-model.md)

## Expansion

**Items 1 to 3.** Write $F(x) = \exp(-e^{-x})$ and $f(x) = e^{-x}F(x)$. Conditioning on $\varepsilon_j = \varepsilon$, alternative $j$ is chosen exactly when $\varepsilon_k \lt V_j - V_k + \varepsilon$ for all $k \ne j$, so by independence

$$
\Pr\big(j \text{ chosen},\ \varepsilon_j \le c\big) = \int_{-\infty}^{c} f(\varepsilon)\prod_{k \ne j} F(V_j - V_k + \varepsilon)\,\mathrm{d}\varepsilon = \int_{-\infty}^{c} e^{-\varepsilon}\exp\!\left(-T_j e^{-\varepsilon}\right)\mathrm{d}\varepsilon ,
$$

where $T_j = \sum_{k=1}^{J} e^{V_k - V_j}$, because $F(V_j - V_k + \varepsilon) = \exp(-e^{V_k - V_j} e^{-\varepsilon})$ and the factor from $f$ contributes the $k = j$ term. The substitution $s = e^{-\varepsilon}$ evaluates the integral as $T_j^{-1}\exp(-T_j e^{-c})$. Letting $c \to \infty$ gives $P_j = 1/T_j = e^{V_j}/\sum_k e^{V_k}$, which is item 1.

For item 2, independence gives $\Pr(U^{\star} \le x) = \prod_k F(x - V_k) = \exp\big(-e^{-x}\sum_k e^{V_k}\big) = \exp\big(-e^{-(x - I(V))}\big)$, a shifted standard Gumbel law, whose mean is $I(V) + \gamma$; differentiating $I(V)$ gives $P_j$.

For item 3, on the event that $j$ is chosen, $U^{\star} = V_j + \varepsilon_j$, so $\{j \text{ chosen},\ U^{\star} \le x\} = \{j \text{ chosen},\ \varepsilon_j \le x - V_j\}$. The formula above with $c = x - V_j$ gives $T_j^{-1}\exp\big(-T_j e^{V_j}e^{-x}\big) = P_j \exp\big(-e^{-x}\sum_k e^{V_k}\big) = P_j\Pr(U^{\star} \le x)$.

**Item 4.** This is the part a proof must still supply. Write $G$ for the common distribution function. Letting all but two or three systematic utilities tend to $-\infty$ reduces the logit form to statements about a few alternatives; a proof must show that the logit form forces $\max(\varepsilon_2 + a, \varepsilon_3 + b)$ and $\varepsilon_2 + \log(e^a + e^b)$ to have the same law for all $a, b \in \mathbb{R}$, by comparing the laws of $\varepsilon_1$ minus each of them, which requires removing the common noise $\varepsilon_1$ even when its characteristic function has zeros, as in Yellott's argument. This yields the functional equation $G(x - a)\,G(x - b) = G(x - \log(e^a + e^b))$, and a proof must show that its only solutions that are continuous distribution functions are $G(x) = \exp(-e^{-(x - \eta)})$. Two alternatives do not suffice: the logit form for $J = 2$ only fixes the logistic law of $\varepsilon_1 - \varepsilon_2$.

## Sources

- Daniel McFadden, "Conditional logit analysis of qualitative choice behavior", in P. Zarembka (ed.), *Frontiers in Econometrics*, Academic Press, 1974, pp. 105–142.
- Daniel McFadden, "Econometric analysis of qualitative response models", in Z. Griliches and M. D. Intriligator (eds.), *Handbook of Econometrics*, Vol. 2, Ch. 24, 1984, [doi:10.1016/s1573-4412(84)02016-x](https://doi.org/10.1016/s1573-4412(84)02016-x).
- Daniel McFadden, "Economic Choices", *The American Economic Review* 91(3):351–378, 2001, [doi:10.1257/aer.91.3.351](https://doi.org/10.1257/aer.91.3.351).
- John I. Yellott, Jr., "The relationship between Luce's Choice Axiom, Thurstone's Theory of Comparative Judgment, and the double exponential distribution", *Journal of Mathematical Psychology* 15(2):109–144, 1977, [doi:10.1016/0022-2496(77)90026-8](https://doi.org/10.1016/0022-2496(77)90026-8).
