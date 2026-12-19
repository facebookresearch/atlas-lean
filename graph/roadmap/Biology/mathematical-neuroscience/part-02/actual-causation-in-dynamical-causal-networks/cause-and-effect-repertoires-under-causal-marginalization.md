# Cause and effect repertoires under causal marginalization

**Setting.** A dynamical causal network has a past slice of $m$ nodes and a future slice of $n$ nodes; past node $j$ takes $q_j \ge 1$ values and future node $i$ takes $r_i \ge 1$ values. Write $\Omega_X$ for the [states](state.md) of a set $X$ of nodes and $\Omega_V$ for the [full states](full-state.md) of the past slice. A [node kernel](node-kernel.md) $K$ gives, for each future node $i$, each $z \in \Omega_V$ and each value $a$ of node $i$, the interventional probability $K_i(z, a)$ of $a$ given $\mathrm{do}(z)$ at fixed background conditions. Assume that:

- each future node $i$ has a set of parents in the past slice, and $K_i(z, \cdot) = K_i(z', \cdot)$ whenever $z$ and $z'$ agree on those parents;
- $K_i(z, a) \ge 0$ and $\sum_a K_i(z, a) = 1$;
- the transition probabilities factorize, $p(z, v) = \prod_i K_i(z, v_i)$, which represents the causal Markov condition and causal sufficiency;
- $(v_{t-1}, v_t)$ is an observed transition, $p(v_{t-1}, v_t) > 0$, and its [occurrences](occurrence.md) are the restrictions $x = v_{t-1}|_X$ and $y = v_t|_Y$.

**Repertoires.** For a set $X$ of past nodes with complement $W$, and $x \in \Omega_X$, let $(x, w)$ be the [intervention](intervention.md) equal to $x$ on $X$ and to $w \in \Omega_W$ on $W$.

- The [single-node effect repertoire](effect-node.md) is $\pi_i(a \mid x) = |\Omega_W|^{-1} \sum_{w \in \Omega_W} K_i((x, w), a)$, and the [effect repertoire](effect.md) on a set $Y$ of future nodes is $\pi(y' \mid x) = \prod_{i \in Y} \pi_i(y'_i \mid x)$ for $y' \in \Omega_Y$.
- The [single-node cause repertoire](cause-node.md) is $\pi(x \mid a_i) = \sum_{w \in \Omega_W} K_i((x, w), a) \big/ \sum_{z \in \Omega_V} K_i(z, a)$. The [cause repertoire](cause.md) of $y' \in \Omega_Y$ over $X$ is the normalized [product](cause-weight.md) $\pi(x \mid y') = \prod_{i \in Y} \pi(x \mid y'_i) \big/ \sum_{x' \in \Omega_X} \prod_{i \in Y} \pi(x' \mid y'_i)$.
- The [unconstrained cause repertoire](unconstrained-cause.md) is $\pi(x) = |\Omega_X|^{-1}$, and the [unconstrained effect repertoire](unconstrained-effect.md) is $\pi(y') = \prod_{i \in Y} |\Omega_V|^{-1} \sum_{z \in \Omega_V} K_i(z, y'_i)$.
- The [effect information](effect-information.md) is $\rho_e(x, y') = \log_2\bigl(\pi(y' \mid x)/\pi(y')\bigr)$, and the [cause information](cause-information.md) is $\rho_c(x', y) = \log_2\bigl(\pi(x' \mid y)/\pi(x')\bigr)$.

These quantities are real numbers, with $u/0 = 0$ and $\log 0 = 0$.

**Theorem.** In this setting, with $y$ the observed occurrence on $Y$ wherever it appears:

1. For all $X$, $Y$ and $x \in \Omega_X$: $\pi(y \mid x) = \prod_{i \in Y} |\Omega_W|^{-1} \sum_{w \in \Omega_W} K_i((x, w), y_i)$.
2. For all $X$, $x \in \Omega_X$ and every future node $i$: the effect repertoire of $x$ on $\{i\}$ at $v_{t,i}$ is $\pi_i(v_{t,i} \mid x)$, and the cause repertoire of $v_{t,i}$ over $X$ at $x$ is $\sum_{w} K_i((x, w), v_{t,i}) / \sum_{z \in \Omega_V} K_i(z, v_{t,i})$.
3. For all $X$ and $Y$, the normalizer of the cause repertoire is positive: $\sum_{x \in \Omega_X} \prod_{i \in Y} \pi(x \mid y_i) > 0$.
4. For all $X$, $Y$ and $x \in \Omega_X$: $\pi(x \mid y) = \prod_{i \in Y} \pi(x \mid y_i) \big/ \sum_{x'} \prod_{i \in Y} \pi(x' \mid y_i)$, $\pi(y \mid x) \ge 0$ and $\pi(x \mid y) \ge 0$.
5. For all $X$, $Y$ and $x \in \Omega_X$: $\sum_{y' \in \Omega_Y} \pi(y' \mid x) = 1$ and $\sum_{x' \in \Omega_X} \pi(x' \mid y) = 1$.
6. Conditioning on the empty future occurrence: for all $X$ and $x \in \Omega_X$, the cause repertoire of the empty occurrence at $x$ is $|\Omega_X|^{-1}$, the effect repertoire of $x$ on the empty set of nodes is $1$, and the cause information of $x$ and the empty occurrence is $0$.
7. Conditioning on the empty past occurrence: for all $Y$, the effect repertoire of the empty occurrence at $y$ is the unconstrained effect repertoire $\pi(y)$, the cause repertoire of $y$ over the empty set of nodes is $1$, and the effect information of the empty occurrence and $y$ is $0$.
8. For all $X$ and $Y$, with $x$ and $y$ the observed occurrences: $\rho_e(x, y) > 0$ if and only if $\pi(y) < \pi(y \mid x)$, and $\rho_c(x, y) > 0$ if and only if $\pi(x) < \pi(x \mid y)$.

## Remarks

The source's claims beyond the statement above. "π(Yt | xt−1) is equivalent to p(Yt | xt−1) (the conditional probability imposing a uniform distribution over the marginalized variables), in the special case that all variables Yi,t ∈ Yt are conditionally independent, given xt−1" (Section 2.3, p. 8). "Note that ρe > 0 is a necessary, but not sufficient, condition for yt to be an actual effect of xt−1 and ρc > 0 is a necessary, but not sufficient, condition for xt−1 to be an actual cause of yt." (Section 2.4, p. 11). For an OR gate and an AND gate both reading $(\mathrm{OR}, \mathrm{AND})_{t-1}$: "In Figure 5A, the occurrence {ORt−1 = 1} raises the probability of {ORt = 1}, and vice versa (Figure 5B), with ρe({ORt−1 = 1}, {ORt = 1}) = ρc({ORt = 1}, {ORt−1 = 1}) = 0.415 bits." (Section 2.4, p. 12).

## Sources

- L. Albantakis, W. Marshall, E. Hoel and G. Tononi, "What Caused What? A Quantitative Account of Actual Causation Using Dynamical Causal Networks", *Entropy* 21 (2019), 459, <https://doi.org/10.3390/e21050459> (PMCID: PMC7514949): Sections 2.1–2.4, Eqs. (1)–(6), (11) and (12).
