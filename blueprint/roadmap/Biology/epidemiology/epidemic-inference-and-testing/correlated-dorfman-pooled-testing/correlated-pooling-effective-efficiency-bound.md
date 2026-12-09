# Correlated pooling effective efficiency bound

This page compares the effective efficiency, meaning the positives found per test, of two-stage Dorfman pooled testing in the low-prevalence limit. It sets pools of correlated samples against pools drawn uniformly at random, when test sensitivity depends on the viral load in the tested sample and pooling dilutes that load.

**Setting.** Two-stage Dorfman testing of a population of size $N$ in pools of size $n$: each pool is tested, and every member of a positive pool is retested individually. Individual $i$ has viral load $U_i \ge 0$, with prevalence $\alpha = P(U_i > 0)$. A test on a sample with viral load $v$ is positive with probability $p(v)$, where $p(0) = 0$, $p(v) > 0$ for $v > 0$ and $p$ is increasing; results are conditionally independent given viral loads. A pool with loads $\mathbf{v} = (v_1,\dots,v_n)$ has pooled load $h(\mathbf{v})$ for an increasing $h$, meaning that $\mathbf u \le \mathbf v$ coordinatewise implies $h(\mathbf u) \le h(\mathbf v)$ (dilution: $h(\mathbf{v}) = \frac1n\sum_i v_i$).

Pools are a uniformly sized random partition of the $N$ individuals, and each pool's members are put in uniformly random order. For each $N$ and each method $\mathrm{P} \in \{\mathrm{NP},\mathrm{CP}\}$ there is a law $\mathbb{P}^{(N)}_{\mathrm{P},\alpha}$ of loads and pools under which $\frac1N\sum_i \mathbf 1\{U_i > 0\}$ has mean $\alpha$. The law of the loads $U_1,\dots,U_N$ alone is written $\mathbb{P}^{(N)}_\alpha$, and the pooling is independent of the loads. *Naive pooling* (NP) forms each pool by drawing $n$ individuals uniformly without replacement. *Correlated pooling* (CP) is any pooling with the following property. Let $C_i$ be a deterministic set of close contacts of $i$. There are constants $0 < \epsilon_0 \le 1 \le \Pi_0$ and $c_1, c_2 > 0$, independent of $\alpha$ and $N$, such that (i) $\mathbb{P}^{(N)}_\alpha(U_i > 0) \in \{0\} \cup [\epsilon_0\alpha, \Pi_0\alpha]$; (ii) $C_i \ne \emptyset$ whenever $\mathbb{P}^{(N)}_\alpha(U_i > 0) > 0$; (iii) $\mathbb{P}^{(N)}_\alpha(U_j > 0 \mid U_i > 0) \ge c_1$ for $j \in C_i$; (iv) $\mathbb{P}^{(N)}_{\mathrm{CP},\alpha}(j \text{ is in the pool of } i) \ge c_2$ for $j \in C_i$.

For a uniformly chosen individual, the law of its viral load given that it is infected is $F^{(N)}_\alpha(v) = \frac{1}{N\alpha}\sum_{i=1}^N \mathbb{P}^{(N)}_\alpha(0 < U_i \le v)$ for $v \ge 0$.

For a pool $J$ chosen uniformly at random let $V_1,\dots,V_n$ be its loads, with $\mathbf V = (V_1,\dots,V_n)$. Let $S$ be the number of infected members (those with $V_i > 0$) and $Y \sim \mathrm{Ber}(p(h(\mathbf V)))$ the pooled result. Let $W_i \sim \mathrm{Ber}(p(V_i))$ be the individual results, $D = \sum_i YW_i$ the positives identified and $\tilde D = \sum_i W_i$. The *single-pool model* $\mathbb{P}_{\mathrm{P},\alpha}$ is the limit as $N \to \infty$ of the joint law of these quantities, assumed to exist, with expectation $\mathbb{E}_{\mathrm{P},\alpha}$. Define

$$
\beta_{\mathrm{P},\alpha} = 1 - \frac{\mathbb{E}_{\mathrm{P},\alpha}[D]}{\mathbb{E}_{\mathrm{P},\alpha}[S]} \quad\text{(overall false negative rate)}, \qquad
\gamma_{\mathrm{P},\alpha} = \frac{\mathbb{E}_{\mathrm{P},\alpha}[D]}{1 + n\,\mathbb{E}_{\mathrm{P},\alpha}[Y]} \quad\text{(positives found per test)}.
$$

For an individual $i$ and a set $\mathbf j$ of other individuals with loads $U_{\mathbf j}$, write $\Lambda^{(N)}_\alpha(i,\mathbf j) = \sup_{u,\mathbf u}\bigl|\mathbb{P}^{(N)}_\alpha(U_i \le u \mid U_{\mathbf j} = \mathbf u) - \mathbb{P}^{(N)}_\alpha(U_i \le u)\bigr|$. Also write $d^{(N)}_\alpha(\epsilon) = \max_{|\mathbf j| < n}\#\{i \notin \mathbf j : \Lambda^{(N)}_\alpha(i,\mathbf j) > \epsilon\}$, where $|\mathbf j|$ is the number of individuals in $\mathbf j$. Assume *sublinear association*: some $\epsilon_N \downarrow 0$ has $d^{(N)}_\alpha(\epsilon_N)/N \to 0$. Then the loads $V_1,\dots,V_n$ are independent under $\mathbb{P}_{\mathrm{NP},\alpha}$, while conditions (i)–(iv) give $\mathbb{P}_{\mathrm{CP},\alpha}(S > 1 \mid S > 0) > 0$ for every $\alpha$.

**Theorem.** Suppose pooling dilutes by averaging, $h(\mathbf v) = \frac1n\sum_i v_i$, and that $F^{(N)}_\alpha = F$ is one distribution, not depending on $\alpha$ or $N$. Let $\delta_\alpha = \mathbb{P}_{\mathrm{CP},\alpha}(Y = 1, \tilde D = 0 \mid S > 0)/\mathbb{P}_{\mathrm{CP},\alpha}(Y = 1, \tilde D > 0 \mid S > 0)$, the odds that a positive-containing pool tests positive but yields no positive on follow-up, and suppose that $\delta = \lim_{\alpha\to0^+}\delta_\alpha$ exists and that the limit of $\gamma_{\mathrm{CP},\alpha}/\gamma_{\mathrm{NP},\alpha}$ as $\alpha \to 0^+$ exists. Then $\lim_{\alpha\to 0^+}\gamma_{\mathrm{CP},\alpha}/\gamma_{\mathrm{NP},\alpha} \ge (1+\delta)^{-1}$.

The source prints $\delta = \mathbb{P}_{\mathrm{CP},\alpha}(Y=1,\tilde D=0\mid S>0)/\mathbb{P}_{\mathrm{CP},\alpha}(Y=1,\tilde D>0\mid S>0)$ outside the limit $\alpha \to 0^+$, which leaves $\alpha$ free in the bound. This page reads it as the limit $\delta$ of $\delta_\alpha$, the only reading under which the bound is a single number.

The source states the bound for every increasing $h$ and every family of load laws. In that generality it can fail: the ratio can tend to $0$ when $h$ registers only pools whose loads are all high and the load law of infected individuals shifts with $\alpha$. This page therefore adds averaging dilution and a fixed law $F$, and it assumes the limits it uses exist.

Since the classical efficiency (people screened per test) equals $\gamma_{\mathrm{P},\alpha}/\bigl((1-\beta_{\mathrm{P},\alpha})\alpha\bigr)$, correlated pooling can have *lower* classical efficiency once dilution is modelled, even though it finds more positives per test.

## Expansion

Under a further sublinear-association assumption on pool-level quantities (Assumption 1 of the source), the population-level effective efficiency converges in probability to $\gamma_{\mathrm{P},\alpha}$ as $N \to \infty$, which is why the single-pool model is the right object. Extra positives in a pool raise the pooled concentration and counteract dilution, which is the mechanism behind this result.

## Sources

- Jiayue Wan, Yujia Zhang and Peter I. Frazier, "Correlation Improves Group Testing: Modeling Concentration-Dependent Test Errors", Management Science 72 (2026), 5507–5527, <https://doi.org/10.1287/mnsc.2021.04217>; numbering as in arXiv:2111.07517: Theorem 2, Section 3.
