# Subdomain and finite-cover revenue bounds

Let $n$ be a nonnegative integer and let $F$ be a [probability distribution](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb{R}_+^n$, where $\mathbb{R}_+=[0,\infty)$. Write $\mathrm{Rev}(G)$ for the [supremum](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md) of expected revenue over incentive compatible (IC) and individually rational (IR) mechanisms for one additive buyer with value distribution $G$, using the mechanism and revenue definitions in [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md). That page takes $n\ge1$; here the same definitions are also used for $n=0$, where individual rationality forces every payment to be $0$, so $\mathrm{Rev}(G)=0$.

For a measurable set $C\subseteq\mathbb{R}_+^n$ with $F(C)>0$, let $F|_C$ denote the conditional distribution, defined for every measurable $D\subseteq C$ by

$$
F|_C(D)=\frac{F(D)}{F(C)}.
$$

If $F(C)=0$, define the weighted expression $F(C)\mathrm{Rev}(F|_C)$ to be $0$, even though $F|_C$ is undefined.

The following two inequalities hold.

1. For every pair of measurable sets $B\subseteq A\subseteq\mathbb{R}_+^n$,

    $$
    F(B)\mathrm{Rev}(F|_B)\le F(A)\mathrm{Rev}(F|_A).
    $$

2. For every nonnegative integer $m$ and every family of measurable sets $A_1,\ldots,A_m\subseteq\mathbb{R}_+^n$ satisfying

    $$
    \bigcup_{i=1}^m A_i=\mathbb{R}_+^n,
    $$

    one has

    $$
    \mathrm{Rev}(F)\le\sum_{i=1}^m F(A_i)\mathrm{Rev}(F|_{A_i}).
    $$

The sets in the cover may overlap. The quantifiers include $n=0$, when $\mathbb{R}_+^0$ consists of the empty vector. Empty sets and sets of probability zero are allowed. For $m=0$ the cover hypothesis does not hold.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md)

## Proof depends on

None.

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, "The menu-size complexity of revenue approximation", Games and Economic Behavior 134 (2022), 281–307, doi:10.1016/j.geb.2021.03.001, §2.3, Sublemma 2.2.1(1)–(2) and its proof, including the footnotes defining weighted revenues on sets of probability zero; also arXiv:1604.06580v4, §2.3. <https://arxiv.org/abs/1604.06580v4>
