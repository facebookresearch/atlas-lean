# Entry thresholds under uncertainty-persistent tariff regimes

In the [Handley–Limão model of export entry under trade policy uncertainty](policy-uncertainty-entry-model.md), replace the three-state regime by any Markov chain on the states $m = 0, 1, 2$, with $\tau_0 \le \tau_1 \le \tau_2$ and transition probabilities $\lambda_{mm'} \ge 0$, $\sum_{m'}\lambda_{mm'} = 1$, that exhibits *uncertainty persistence*: for $m = 0, 1$, row $m + 1$, as a lottery on the ordered states $0 < 1 < 2$, [first-order dominates](../../choice-and-utility/first-order-stochastic-dominance/first-order-dominates.md) row $m$, which on three states says $\sum_{m' \ge k}\lambda_{m+1,m'} \ge \sum_{m' \ge k}\lambda_{mm'}$ for $k = 1, 2$. The values $\Pi^e$, the Bellman equation and entry are defined as in the model, with $\mathbb E_s$ taken under these probabilities; say that a firm with cost $c$ *enters* in state $s$ if $\Pi^e(a_s, c) - K \ge \beta\mathbb E_s\Pi(a_{s'}, c)$.

**Theorem.** Fix $c > 0$. If the firm enters in state $s$, it enters in every state $s' \le s$. So the states in which it enters are those with tariff index below a threshold.


## Depends on

- [Handley–Limão model of export entry under trade policy uncertainty](policy-uncertainty-entry-model.md)
- [First-order stochastic dominance of finite lotteries](../../choice-and-utility/first-order-stochastic-dominance/first-order-dominates.md)

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Banach's fixed-point theorem: uniqueness](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)

## Sources

- K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for China and the United States", *American Economic Review* 107(9):2731–2783, 2017, <https://doi.org/10.1257/aer.20141419>: Section I.C, footnote 7 (uncertainty persistence as first-order stochastic dominance of the rows), and the appendix, Lemma 1 and its proof ((34)–(35), the option value of waiting and the observations (i)–(iii) that waiting is more attractive at higher tariffs and that iteration preserves monotonicity). The source states the threshold as a tariff; on three states it is the threshold in the tariff index stated here. (Read in the published version.)
