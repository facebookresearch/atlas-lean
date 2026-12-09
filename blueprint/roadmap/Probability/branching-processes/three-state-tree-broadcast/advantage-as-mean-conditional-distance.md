# Reconstruction advantage as an average of conditional-law distances

Let the root spin be uniform on $\{0,1,2\}$. Write $P_i$ for the probability mass function of an observation given root spin $i$, and $m(y)=(P_0(y)+P_1(y)+P_2(y))/3$ for its marginal mass. Take the posterior coordinate $p_i(y)=P_i(y)/(3m(y))$ when $m(y)>0$ and $p_i(y)=1/3$ otherwise. For probability mass functions $P,Q$, write $d_{\rm TV}(P,Q)=\tfrac12\sum_y |P(y)-Q(y)|$.

The expected distance of the posterior from the prior can be computed without dividing by an observation mass:

$$
\sum_y m(y)\,\frac12\sum_{i=0}^2 \left|p_i(y)-\tfrac13\right|
=\frac13\sum_{i=0}^2 d_{\rm TV}(P_i,m).
$$

## Depends on

- [Marginal](marginal.md)
- [Expected TV](expected-tv.md)

## Proof depends on

- [Posterior mul marginal](posterior-mul-marginal.md)

## Proof outline

At each $y$, the weighted absolute deviation for spin $i$ is $|P_i(y)-m(y)|/3$. If $m(y)=0$, all three conditional masses vanish, so both sides of this pointwise identity are zero.

## Sources

- [OpenAI, three-state model: marginal mass and null observations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThreeState/Basic.lean#L124-L139).
- [Weighted absolute deviation and `advantage_eq_tvMass`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThreeState/Basic.lean#L160-L217), for the [uniform-null posterior convention](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateSupercritical.lean#L53-L70).
