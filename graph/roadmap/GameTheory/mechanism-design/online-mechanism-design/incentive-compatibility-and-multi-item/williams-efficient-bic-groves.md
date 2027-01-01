# Efficient BIC mechanisms are interim Groves

Williams showed that with independent types every efficient Bayesian incentive-compatible mechanism has the same interim payments as a Groves mechanism, up to constants; consequently the Groves mechanism that leaves the worst-off type with zero rent maximizes expected revenue among efficient, Bayesian incentive-compatible, interim individually rational mechanisms.

**Setting.** There are $n\ge 2$ agents and a finite set $K$ of decisions. Agent $i$ has a type $t_i\in[a_i,b_i]$ drawn independently with a positive density, and utility $v_i(k,t_i)-p_i$, where $v_i(k,\cdot)$ is absolutely continuous with integrable derivative and $p_i$ is a payment. Fix a measurable efficient rule $k^*(t)\in\arg\max_k\sum_j v_j(k,t_j)$. A Groves mechanism chooses $k^*$ and charges

$$
p_i^{G}(t)=h_i(t_{-i})-\sum_{j\ne i}v_j\bigl(k^*(t),t_j\bigr)
$$

for some measurable functions $h_i$ such that $h_i(t_{-i})$ has finite expectation. Write $P_i(t_i)$ for the interim expected payment of type $t_i$ and $U_i(t_i)$ for its interim utility.

**Theorem (Williams 1999).** (a) Fix a Groves mechanism with interim payments $P_i^G$. If a mechanism with decision rule $k^*$ and measurable payments $p_i$ whose interim expectations are finite at every type is Bayesian incentive compatible, that is, if truth-telling is optimal at the interim stage for every type, then for each $i$ there is a constant $c_i$ such that $P_i(t_i)=P_i^G(t_i)+c_i$ for all $t_i$. The constant depends on the Groves mechanism that was fixed. (b) Among efficient, Bayesian incentive-compatible mechanisms with $U_i(t_i)\ge 0$ for all $i$ and $t_i$, expected revenue $\sum_i\mathbb{E}[p_i]$ is maximized by the Groves mechanism whose functions $h_i$ make

$$
\min_{t_i\in[a_i,b_i]}U_i(t_i)=0\qquad\text{for every }i .
$$

When the Clarke pivot $h_i(t_{-i})=\max_k\sum_{j\ne i}v_j(k,t_j)$ attains this normalization, the maximizer is the Vickrey–Clarke–Groves mechanism.

## Depends on

None.

## Proof depends on

None.

## Expansion

- In any efficient mechanism, Bayesian incentive compatibility and the envelope theorem give $U_i'(t_i)=\mathbb{E}_{t_{-i}}[\partial_{t_i}v_i(k^*(t),t_i)]$ almost everywhere, so $U_i$ is pinned down by $k^*$ up to an additive constant.
- A Groves mechanism with the same decision rule satisfies the same envelope formula, hence interim payments of the two mechanisms differ by a constant, proving (a).
- Expected revenue equals expected total value under $k^*$ minus $\sum_i\mathbb{E}[U_i]$, so it is maximized by making each $U_i$ as low as interim participation allows, which is the normalization $\min U_i=0$ in (b).

## Sources

- [Williams, A characterization of efficient, Bayesian incentive compatible mechanisms, Economic Theory 14 (1999), 155-180](https://doi.org/10.1007/s001990050286)
