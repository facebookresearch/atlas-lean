# Multiproduct monopoly bundling problem

The bundling problem asks how a monopolist selling several goods should price individual goods and bundles to consumers with privately known additive values. It nests separate selling, pure bundling and mixed bundling as restrictions on the menu of prices.

**Setting.** A monopolist sells goods $K=\{1,\dots,m\}$ with constant marginal costs $c_k\ge 0$. A unit mass of consumers has value vectors $v\in[0,\infty)^m$ distributed according to a probability measure $F$. Values are additive: a set $S\subseteq K$ is worth $v_S=\sum_{k\in S}v_k$, each consumer wants at most one unit of each good, and utility is quasilinear. Write $c_S=\sum_{k\in S}c_k$.

**Definition (bundling problem).** A *menu* is a map $p:2^K\to[0,\infty]$ with $p(\emptyset)=0$, where $p(S)=\infty$ means $S$ is not offered; menus are taken subadditive over disjoint unions, since consumers can assemble a set from its parts. A consumer of type $v$ buys a set

$$
S^*(v)\in\arg\max_{S\subseteq K}\big(v_S-p(S)\big),
$$

with ties broken in the seller's favor. The monopolist maximizes

$$
\Pi(p)=\int\big(p(S^*(v))-c_{S^*(v)}\big)\,dF(v).
$$

*Separate selling* restricts to $p(S)=\sum_{k\in S}p_k$; *pure bundling* offers only $\emptyset$ and $K$; *mixed bundling* allows any menu. For $m=2$ a mixed-bundling menu is $(p_1,p_2,p_{12})$, a strict bundle discount meaning $p_{12}<p_1+p_2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Adams and Yellen (1976), Commodity Bundling and the Burden of Monopoly, Quarterly Journal of Economics 90](https://doi.org/10.2307/1886045)
