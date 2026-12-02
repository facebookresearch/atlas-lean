# Entry thresholds under uncertainty-persistent tariff regimes

In the [Handley–Limão model of export entry under trade policy uncertainty](policy-uncertainty-entry-model.md), replace the three-state regime by any Markov chain on the states $m = 0, 1, 2$, with $\tau_0 \le \tau_1 \le \tau_2$ and transition probabilities $\lambda_{mm'} \ge 0$, $\sum_{m'}\lambda_{mm'} = 1$, that exhibits *uncertainty persistence*: for $m = 0, 1$, row $m + 1$, as a lottery on the ordered states $0 < 1 < 2$, [first-order dominates](../../choice-and-utility/first-order-stochastic-dominance/first-order-dominates.md) row $m$, which on three states says $\sum_{m' \ge k}\lambda_{m+1,m'} \ge \sum_{m' \ge k}\lambda_{mm'}$ for $k = 1, 2$. The values $\Pi^e$, the Bellman equation and entry are defined as in the model, with $\mathbb E_s$ taken under these probabilities; say that a firm with cost $c$ *enters* in state $s$ if $\Pi^e(a_s, c) - K \ge \beta\mathbb E_s\Pi(a_{s'}, c)$.

**Theorem.** Fix $c > 0$.

1. The Bellman equation has exactly one solution $(\Pi(a_0, c), \Pi(a_1, c), \Pi(a_2, c))$.
2. If the firm enters in state $s$, it enters in every state $s' \le s$. So the states in which it enters are those with tariff index below a threshold.

**Proof.** Write $\pi_s = \pi(a_s, c)$, $\Pi^e_s = \Pi^e(a_s, c)$ and $P = (\lambda_{mm'})$. Since $a_s$ is proportional to $\tau_s^{-\sigma}$, $\pi_0 \ge \pi_1 \ge \pi_2$.

*Values of exporting.* By the Markov property $\Pi^e = \pi + \beta P\Pi^e$, and since $\beta < 1$ and $P$ is stochastic, $I - \beta P$ is invertible, so $\Pi^e = (I - \beta P)^{-1}\pi$ is a well-defined vector.

*Option values.* For $\Pi \in \mathbb R^3$ put $V_s = \Pi_s - \Pi^e_s + K$. Using $\Pi^e_s = \pi_s + \beta\sum_{s'}\lambda_{ss'}\Pi^e_{s'}$,

$$\beta\sum_{s'}\lambda_{ss'}\Pi_{s'} - (\Pi^e_s - K) = g_s(V), \qquad g_s(V) = \beta\sum_{s'}\lambda_{ss'}V_{s'} - \pi_s + K(1 - \beta),$$

so $\Pi$ solves the Bellman equation exactly when $V = T(V)$ with $T(V)_s = \max\{0, g_s(V)\}$, and the firm enters in state $s$ exactly when $g_s(V) \le 0$.

*Contraction.* Give $\mathbb R^3$ the metric of the maximum norm, under which it is a nonempty complete metric space. Since $t \mapsto \max\{0, t\}$ is $1$-Lipschitz and each row of $P$ sums to $1$,

$$|T(V)_s - T(W)_s| \le \beta\sum_{s'}\lambda_{ss'}|V_{s'} - W_{s'}| \le \beta\|V - W\|,$$

so $T$ is contracting with constant $\beta$.

*An invariant set.* Let $S = \{V \in \mathbb R^3 : V_0 \le V_1 \le V_2\}$, a closed, hence complete, subset containing $0$. For $V \in S$ and each $s$, summation by parts gives

$$\sum_{s'}\lambda_{ss'}V_{s'} = V_0 + (V_1 - V_0)\sum_{s' \ge 1}\lambda_{ss'} + (V_2 - V_1)\lambda_{s2},$$

which is nondecreasing in $s$ by uncertainty persistence, as $V_1 - V_0, V_2 - V_1 \ge 0$. Since $-\pi_s$ is nondecreasing in $s$, so is $g_s(V)$, and therefore so is $T(V)_s$: $T$ maps $S$ into itself.

*Parts 1 and 2.* By the [fixed point theorem on a complete invariant set](../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md), applied with $x = 0 \in S$, $T$ has a fixed point $V^* \in S$. By [uniqueness of the fixed point](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md), every fixed point of $T$ on $\mathbb R^3$ equals $V^*$; this proves part 1. Since $V^* \in S$, $g_s(V^*)$ is nondecreasing in $s$, so $g_s(V^*) \le 0$ implies $g_{s'}(V^*) \le 0$ for every $s' \le s$, which is part 2.

## Depends on

- [Handley–Limão model of export entry under trade policy uncertainty](policy-uncertainty-entry-model.md)
- [First-order stochastic dominance of finite lotteries](../../choice-and-utility/first-order-stochastic-dominance/first-order-dominates.md)

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Banach's fixed-point theorem: uniqueness](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)

## Sources

- K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for China and the United States", *American Economic Review* 107(9):2731–2783, 2017, <https://doi.org/10.1257/aer.20141419>: Section I.C, footnote 7 (uncertainty persistence as first-order stochastic dominance of the rows), and the appendix, Lemma 1 and its proof ((34)–(35), the option value of waiting and the observations (i)–(iii) that waiting is more attractive at higher tariffs and that iteration preserves monotonicity). The page makes the source's iteration argument precise with the contraction principle on the set of nondecreasing option values. The source states the threshold as a tariff; on three states it is the threshold in the tariff index stated here. (Read in the published version.)
