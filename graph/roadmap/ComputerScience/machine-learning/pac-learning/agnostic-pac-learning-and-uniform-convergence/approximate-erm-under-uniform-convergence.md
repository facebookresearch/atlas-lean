# Approximate empirical risk minimization under uniform convergence

Let $Z$ be a measurable space of examples, $\ell$ a real-valued loss on hypotheses and examples, and $C$ a nonempty class of hypotheses with $\ell(h,z)\ge0$ for all $h\in C$ and $z\in Z$. Write $L_S$ and $L_D$ for the empirical and the expected risk, and let $\eta\ge0$.

1. Let the sample $S$ be [$\varepsilon$-representative](uniform-convergence-property-and-eps-representative-samples.md) for $C$ and a distribution $D$, and let $\hat h\in C$ satisfy $L_S(\hat h)\le L_S(h)+\eta$ for all $h\in C$. Then $L_D(\hat h)\le L_D(h)+2\varepsilon+\eta$ for all $h\in C$.
2. Suppose that $C$ has the uniform convergence property with sample complexity $m^{UC}$. Let $\varepsilon,\delta\in(0,1)$, let $m\ge1$ with $m\ge m^{UC}(\varepsilon/2,\delta)$, and let $A\colon Z^m\to C$ satisfy $L_S(A(S))\le L_S(h)+\eta$ for all $S\in Z^m$ and $h\in C$. Then for every distribution $D$ the set of the samples $S\in Z^m$ with $L_D(A(S))>\inf_{h\in C}L_D(h)+\varepsilon+\eta$ has outer measure at most $\delta$ under $D^m$.
3. If $\eta>0$, then a map $A$ as in assertion 2 exists for every $m\ge1$. So a nonempty class with a nonnegative loss and the uniform convergence property is [agnostic PAC learnable](../agnostic-pac-learning/is-agnostic-paclearnable.md) for all distributions, also if some samples have no empirical risk minimizer. For the accuracy $\varepsilon$ and the confidence $\delta$ the sample size $\max(1,m^{UC}(\varepsilon/4,\delta))$ suffices.

## Depends on

- [Uniform convergence property and eps-representative samples](uniform-convergence-property-and-eps-representative-samples.md)
- [Agnostic PAC learnability for a general loss](../agnostic-pac-learning/is-agnostic-paclearnable.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)

## Proof depends on

None.

## Expansion

First compare assertion 1 with Lemma 4.2 of the cited book, which is the case $\eta=0$. A good expansion separates the comparison on one sample from the bound for the probability.

## Related topics

- [Uniform convergence implies ERM is an agnostic PAC learner](uniform-convergence-implies-erm-is-an-agnostic-pac-learner.md), for exact minimizers
- [Empirical risk minimization under a uniform deviation bound](../../generalization-bounds-and-concentration/risk-le-add-two-mul-of-forall-abs-sub-le.md), assertion 1 for $\eta=0$

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014, Definitions 4.1 and 4.3, for representative samples and uniform convergence, and Lemma 4.2 and Corollary 4.4, for exact minimizers (not read; unverified). The form given here and its proof are derived here.
