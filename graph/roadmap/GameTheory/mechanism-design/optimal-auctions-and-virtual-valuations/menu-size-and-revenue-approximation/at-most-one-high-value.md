# At most one high value

Let $n\ge2$ be an integer, let $R\in[0,\infty)$ be a finite real number, let $0<\varepsilon<1$, and let $H$ be a real number satisfying

$$
H\ge\frac{2n(n-1)R}{\varepsilon}.
$$

Let $F_1,\ldots,F_n$ be probability distributions on $\mathbb{R}_+=[0,\infty)$, and let $F=F_1\times\cdots\times F_n$ be their product distribution, so the item values are independent. Suppose that

$$
\max_{1\le i\le n}\mathrm{Rev}(F_i)\le R.
$$

Here $\mathrm{Rev}(G)$ is the supremum of expected revenue over incentive compatible (IC) and individually rational (IR) mechanisms for one additive buyer with value distribution $G$, as defined in [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md). For such a mechanism $\mathcal{M}$ with payment rule $p_{\mathcal{M}}$, write $\mathrm{Rev}_{\mathcal{M}}(G)=\mathbb{E}_{v\sim G}[p_{\mathcal{M}}(v)]$.

Define

$$
\mathrm{EU}_H^n=
\left\{v=(v_1,\ldots,v_n)\in\mathbb{R}_+^n:
\left|\{i\in\{1,\ldots,n\}:v_i>H\}\right|\le1\right\}.
$$

Write $E=\mathrm{EU}_H^n$. For a measurable set $A\subseteq\mathbb{R}_+^n$ with $F(A)>0$, let $F|_A$ be the conditional distribution, defined for every measurable $B\subseteq A$ by

$$
F|_A(B)=\frac{F(B)}{F(A)}.
$$

All three conclusions below hold.

1. $F(\mathrm{EU}_H^n)>0$, so the conditional distribution $G=F\vert_{E}$ is defined.
2. The optimal revenue of the conditional distribution satisfies

   $$
   \mathrm{Rev}(G)\ge(1-\varepsilon)\mathrm{Rev}(F).
   $$

3. For every $a\in(0,1]$ and every IC and IR $n$-item mechanism $\mathcal{M}$, the inequality

   $$
   \mathrm{Rev}_{\mathcal{M}}(G) \ge a\,\mathrm{Rev}(G)
   $$

   implies, for the same mechanism,

   $$
   \mathrm{Rev}_{\mathcal{M}}(F)
   \ge(1-\varepsilon)a\,\mathrm{Rev}(F).
   $$

The hypotheses include $R=0$ and allow $H=0$ when $R=0$.

## Expansion

- Account for the boundary case $R=H=0$ in Lemma 2.2. The source's posted-price tail estimate divides by $H$, and its displayed argument does not separately treat this case.
- Supply the arbitrary-independent-block product bound cited in the source's Theorem 2.1 from Hart and Nisan. The linked Hart–Nisan page states the two-single-item case; the double-tail argument uses the bound for blocks of items.
- Supply a stated result and proof for the comparison used in the source's double-tail calculation: the sum of the optimal revenues of the two single-item blocks and the complementary block is at most $\mathrm{Rev}(F)$. This comparison concerns suprema over arbitrary IC and IR mechanisms, including an empty complementary block when $n=2$.

## Depends on

- [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md)

## Proof depends on

- [Subdomain and finite-cover revenue bounds](subdomain-and-cover-revenue-bounds.md)
- [Hart–Nisan, Theorem 1](../../revenue-maximization-with-multiple-items/optimal-revenue-prod-le-two-mul-add-opti.md)
- The source's Theorem 2.1: the product bound for arbitrary independent blocks, cited there from Hart and Nisan.
- The source's proof of Lemma 2.2 in §2.3: the posted-price tail estimate, the positive-probability estimate, the double-tail revenue estimate, and the weighted conditional-revenue inequality.
- The source's double-tail comparison of the sum of optimal revenues of disjoint blocks with the full optimal revenue, and its decomposition of the revenue of the same mechanism over the conditioning event and its complement.

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, "The menu-size complexity of revenue approximation", Games and Economic Behavior 134 (2022), 281–307, doi:10.1016/j.geb.2021.03.001, §2.3, the definitions of $\mathrm{EU}_H^n$ and $F|_A$, Lemma 2.2(1)–(3) and its proof; Theorem 2.1 for the cited independent-block product bound; also arXiv:1604.06580v4, §2.3 and Theorem 2.1. <https://arxiv.org/abs/1604.06580v4>
