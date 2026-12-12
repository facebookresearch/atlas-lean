# Robustness and separation

Carroll showed that when a seller knows the distribution of a buyer's value for each good but nothing about how the values are correlated, selling each good separately at its own monopoly price maximizes the revenue the seller can guarantee against every joint distribution.

**Setting.** A seller offers $k\ge 1$ goods to one buyer with values $v=(v_1,\dots,v_k)\in\mathbb{R}^k_+$ and utility $v\cdot q-t$ for allocation probabilities $q\in[0,1]^k$ and payment $t$. The seller knows the marginal distribution $F_i$ of each $v_i$, each with bounded support in $\mathbb{R}_+$, but not the joint distribution. A mechanism is a menu of pairs $(q,t)$, equivalently a direct mechanism that is incentive compatible and individually rational for every $v$. For a mechanism $M$ and a joint distribution $\pi$, let $\mathrm{Rev}(M,\pi)$ be expected revenue, and let $\Pi(F_1,\dots,F_k)$ be the set of joint distributions with these marginals. Write

$$
R_i^*=\sup_{p\ge 0}\,p\cdot\Pr_{F_i}(v_i\ge p)
$$

for the optimal single-good revenue. The supremum is attained, because $p\cdot\Pr_{F_i}(v_i\ge p)$ is upper semicontinuous in $p$ and the support is bounded.

**Theorem (Carroll 2017).** The mechanism that sells each good $i$ separately at a price attaining $R_i^*$, the buyer buying when indifferent, maximizes guaranteed revenue:

$$
\sup_{M}\ \inf_{\pi\in\Pi(F_1,\dots,F_k)}\mathrm{Rev}(M,\pi)=\sum_{i=1}^k R_i^* ,
$$

and separate sales achieve $\sum_i R_i^*$ against every joint distribution.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Separate selling earns $\sum_i R_i^*$ under every coupling, because each good's revenue depends only on its marginal.
- For an arbitrary mechanism, construct a joint distribution with the given marginals, via a duality argument for the seller's problem, under which the mechanism's revenue is at most $\sum_i R_i^*$.
- The construction couples the goods so that, in a suitable dual, the buyer's incentive constraints decompose good by good, reducing the bound to the one-good monopoly problem for each marginal.

## Sources

- [Carroll, Robustness and Separation in Multidimensional Screening, Econometrica 85 (2017), 453-488](https://doi.org/10.3982/ecta14165)
