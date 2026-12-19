
# Optimal acceptance follows a reservation signal

In the [marriage market with noisy signals](marriage-market-with-noisy-signals.md), let $\sigma_x$ be a stationary strategy profile of women. Then:

1. there is a unique nonnegative bounded function $v$ on $[\underline\theta, \bar\theta] \times [\underline y, \bar y]$ that satisfies the man's functional equation;
2. if the set of types $x$ for which $\Lambda_x$ has positive Lebesgue measure has positive measure, then for every type $y$ an optimal strategy of the man is the reservation-signal strategy with a threshold $\hat\theta(y) \in [\underline\theta, \bar\theta)$.

## Depends on

- [Marriage market with noisy signals](marriage-market-with-noisy-signals.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): a proof prerequisite, for item 1.
- [An integral identity for products of integrals](an-integral-identity-for-products-of-integrals.md): a proof prerequisite, for the strict increase of $\gamma$ in $\theta$.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- write $E[\xi(\cdot, y)] = \int \xi(\theta, y)\, m(\theta)\, d\theta$ and

    $$G(c) = \int a(\theta, y) \max\{\gamma(\theta, y) - \beta c,\ 0\}\, m(\theta)\, d\theta.$$

    Write $c=E[v(\cdot,y)]$. The functional equation is $v(\theta,y)=\beta c+a(\theta,y)\max\{\gamma(\theta,y)-\beta c,0\}$, with the gain term set to zero when $a=0$. Integrating gives $(1-\beta)c=G(c)$. The positive-part map is 1-Lipschitz, $0\le a\le1$ and $\int m=1$, so $G$ is $\beta$-Lipschitz; it is also nonincreasing and nonnegative. Thus $(1-\beta)c-G(c)$ is strictly increasing and continuous, nonpositive at $0$ and nonnegative at $G(0)/(1-\beta)$. The intermediate value theorem gives a unique root. Substituting it into the formula for $v$ gives the bounded nonnegative solution, whose integral is $c$.

- Under item 2's hypothesis, $a(\theta,y)>0$ for every signal. The acceptance-weighted posterior density has strict monotone likelihood ratios on its positive-measure support, inherited from $m(\theta\mid x)$. Applying the [integral identity for products of integrals](an-integral-identity-for-products-of-integrals.md) to the two acceptance-weighted posteriors shows that their normalized mean payoff $\gamma(\theta,y)$ is strictly increasing in $\theta$.
- If no signal strictly below $\bar\theta$ satisfied $\gamma(\theta,y)\ge\beta c$, the gain could be nonzero only at the top signal, which has probability zero. Then $G(c)=0$ and $c=0$, contrary to $\gamma(\theta,y)>0$ on the signal interval. So $\hat\theta(y)=\inf\{\theta:\gamma(\theta,y)\ge\beta c\}$ lies in $[\underline\theta,\bar\theta)$. By monotonicity, accepting at or above the threshold maximizes the Bellman expression except possibly at the threshold itself, a null event. Summing the one-period Bellman inequalities gives optimality because the bounded discounted continuation tends to zero. No continuity of $\gamma$ is needed.

## Sources
- H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory* 129(1):81–113, 2006, <https://doi.org/10.1016/j.jet.2005.01.008> (version read: the typeset journal article): Section 3.1, Proposition 1 and its proof (pp. 87–88). The source states the hypothesis of item 2 as nonemptiness of $\Lambda_x$; this page requires positive Lebesgue measure.
