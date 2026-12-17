# Deng–Mao–Sivan–Wang: constant approximation of first-best gains from trade

In bilateral trade with independent private values, the better of the mechanisms in which the seller or the buyer posts a profit-maximizing take-it-or-leave-it price achieves at least a tenth of the first-best gains from trade, so the second-best mechanism does as well.

**Theorem (Deng, Mao, Sivan and Wang, 2022).** Let the seller's cost $c\sim G$ and the buyer's value $v\sim F$ be independent, where $F$ and $G$ are continuous distributions on $[0,1]$ with positive densities. The first-best gains from trade are $\mathrm{FB}=\mathbb E[(v-c)\mathbf 1\{v\ge c\}]$. The second best $\mathrm{SB}$ is the supremum of the expected gains from trade over mechanisms that are Bayesian incentive compatible, individually rational and weakly budget balanced (the buyer's payment is always at least the seller's receipt). In the seller-pricing mechanism the seller with cost $c$ posts a price $r_c\in\arg\max_p(p-c)(1-F(p))$ and trade occurs if and only if $v\ge r_c$; its gains from trade are $\mathrm{SellerP}=\mathbb E[(v-c)\mathbf 1\{v\ge r_c\}]$. In the buyer-pricing mechanism the buyer with value $v$ posts $r'_v\in\arg\max_p(v-p)G(p)$ and trade occurs if and only if $c\le r'_v$, with gains $\mathrm{BuyerP}=\mathbb E[(v-c)\mathbf 1\{c\le r'_v\}]$. Both maximizers exist, because each objective is continuous, is nonpositive outside a compact interval and is $0$ at an endpoint of that interval. Both mechanisms are Bayesian incentive compatible, individually rational and strongly budget balanced; as direct mechanisms, the price-setting agent reports her type and the mechanism posts her optimal price, and the other agent trades if and only if his reported type makes the trade profitable. Then, for any measurable choice of the maximizing prices,

$$
\mathrm{FB}\le2\,\mathrm{SellerP}+8\,\mathrm{BuyerP}\le10\max(\mathrm{SellerP},\mathrm{BuyerP})\le10\,\mathrm{SB},
$$

and symmetrically $\mathrm{FB}\le8\,\mathrm{SellerP}+2\,\mathrm{BuyerP}$, so running the seller-pricing mechanism with probability $\alpha$ and the buyer-pricing mechanism otherwise yields at least $\mathrm{FB}/10$ for every $\alpha\in[0.2,0.8]$. A refinement of the argument gives $\mathrm{FB}\le8.23\max(\mathrm{SellerP},\mathrm{BuyerP})$. By the Myerson–Satterthwaite theorem $\mathrm{SB}$ can be strictly smaller than $\mathrm{FB}$.

## Expansion

Let $\mu(x)=F^{-1}((1+F(x))/2)$ be the median of $v$ conditioned on $v\ge x$, and let $\mu^{(k)}$ denote the $k$-fold iterate. Keeping the better half of each conditional distribution gives $\mathrm{FB}\le2\int\int_{\mu(c)}^1(v-c)\,dF(v)\,dG(c)$. The seller's optimal profit is at least that of posting $\mu(c)$, and the gains from trade of seller pricing are at least the seller's profit, so $\mathrm{SellerP}\ge\int\int_{\mu(c)}^1(\mu(c)-c)\,dF(v)\,dG(c)$. Likewise the buyer may post $\mu^{(-2)}(v)$, which gives $\mathrm{BuyerP}\ge\int\int_{\mu^{(2)}(c)}^1(v-\mu^{(-2)}(v))\,dF(v)\,dG(c)$. For each fixed $c$, the excess $\int_{\mu(c)}^1(v-\mu(c))\,dF(v)$ splits over the quantile intervals $[\mu^{(k)}(c),\mu^{(k+1)}(c)]$. Each piece is bounded by price increments $\mu^{(t+1)}(c)-\mu^{(t)}(c)$; since every interval carries half the remaining mass, these increments are compared with the buyer-pricing integrand, and the result is $\mathrm{FB}(c)\le2\,\mathrm{SellerP}(c)+8\,\mathrm{BuyerP}(c)$. Integrating over $c$ gives the main inequality. Replacing the median by the $\lambda$-quantile of the conditional distribution gives $\mathrm{FB}(c)\le\frac{1}{1-\lambda}\mathrm{SellerP}(c)+\frac{1}{\lambda(1-\lambda)^2}\mathrm{BuyerP}(c)$, and $\lambda=0.311$ gives the constant $8.23$. The randomized statement combines the two symmetric inequalities.

Key unstated prerequisites needed before this node is ready for formalization:

- Bayesian incentive compatibility, interim individual rationality and weak and strong budget balance for bilateral trade
- generalized inverses and conditional quantiles of continuous distributions, and Lebesgue–Stieltjes integrals over quantile intervals
- measurable selection of maximizing prices

## Depends on

- [Myerson–Satterthwaite theorem](../myerson-satterthwaite.md)

## Proof depends on

- [Myerson–Satterthwaite theorem](../myerson-satterthwaite.md)

## Sources

- Yuan Deng, Jieming Mao, Balasubramanian Sivan and Kangning Wang, "Approximately efficient bilateral trade", Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022), 2022, pp. 718–721, [https://doi.org/10.1145/3519935.3520054](https://doi.org/10.1145/3519935.3520054) (main theorem, stated in the abstract).
- Yuan Deng, Jieming Mao, Balasubramanian Sivan and Kangning Wang, "Approximately efficient bilateral trade", preprint, [https://arxiv.org/abs/2111.03611v1](https://arxiv.org/abs/2111.03611v1) ( definitions in Section 1, Theorem 1, Remarks 1–3, Lemma 1 in Section 2, Appendix A).
