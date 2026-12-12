# Search market with obfuscation

$N \ge 2$ firms sell a homogeneous good at zero marginal cost to a unit mass of consumers. A fraction
$\mu \in (0, 1)$ of consumers are *costless searchers*, who learn all prices; the others are *costly searchers*, who
incur disutility $g(t)$ from spending total time $t$ searching, where $g(0) = 0$ and $g$ is twice continuously
differentiable, strictly increasing and weakly convex. Each consumer has the same downward-sloping demand $D(p)$ at price $p$, with
$\int_0^\infty D(x)\,dx < \infty$; the revenue $R(p) = pD(p)$ is continuously differentiable with a unique maximizer
$p_m$ and $R'(p) > 0$ for $p < p_m$.

Firms simultaneously choose prices $p_i$ and *obfuscation levels* $t_i \ge 0$, at cost $c(t_i)$ to firm $i$, where $c$
is differentiable with $c(0) = 0$ and $c' \ge 0$. Learning firm $i$'s price takes time $\tau + t_i$, with $\tau > 0$
exogenous, so a costly searcher who has visited firms $i_1, \dots, i_k$ has incurred
$g(k\tau + t_{i_1} + \dots + t_{i_k})$. Costless searchers can buy from any firm. Costly searchers search sequentially:
each search draws a new randomly selected firm, a firm's obfuscation level is seen only on visiting it, consumers hold
rational expectations about the distribution of obfuscation levels, and they may stop and buy, at no further cost,
from any firm visited.

An *SE* is a symmetric sequential equilibrium: a symmetric, sequentially rational strategy profile in which a consumer
who observes a deviation by one firm continues to believe that the other firms follow their equilibrium strategies.
Its *price distribution* $F$ is the distribution of the price a firm charges. An SE is *nontrivial* when every costly
searcher obtains at least one price quote. The *value of search* after observing a lowest price $p_0$ is
$V(p_0) = \int_{\underline p}^{p_0} D(p)\,F(p)\,dp$, where $\underline p$ is the infimum of the support of $F$, and
$V(\infty)$ is its value with no quote yet.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Ellison and A. Wolitzky, "A search cost model of obfuscation", *RAND Journal of Economics* 43(3):417–441, 2012, <https://doi.org/10.1111/j.1756-2171.2012.00180.x>, Section 2 (the model, the timing of the game, footnotes 11 and 13 on recall and on the beliefs of the
  sequential equilibrium, the value of search $V(p_0)$, and nontrivial equilibria), pp. 421–423.
