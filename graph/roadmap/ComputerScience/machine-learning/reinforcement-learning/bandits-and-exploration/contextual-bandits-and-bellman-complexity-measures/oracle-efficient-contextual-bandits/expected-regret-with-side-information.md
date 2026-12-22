# Expected regret in contextual bandits with side information

Let $K$ be a positive integer and write $[K]=\{1,\ldots,K\}$. In round $t$ a context $X_t$ and a vector of arm rewards $r_t$ are drawn together. The pairs are independent with common law $P$ on $\mathcal X\times[0,1]^K$, where $\mathcal X$ is the context space. An algorithm $B$ sees $X_t$ before choosing one arm $A_t\in[K]$. It may use its own randomness and the earlier triples $(X_i,A_i,r_{i,A_i})$ for $i<t$. Of the current rewards it sees only $r_{t,A_t}$, after it acts.

For a policy $h:\mathcal X\to[K]$, put $R(h)=\mathbb E_{(X,r)\sim P}[r_{h(X)}]$. Given a nonempty class $H$ of such policies and a positive integer horizon $T$, the expected regret of $B$ against $H$ is

$$
\Delta R(B,H,T)=\sup_{h\in H}\left(T R(h)-\mathbb E\left[\sum_{t=1}^T r_{t,A_t}\right]\right).
$$

The expectation over play includes the randomness of both the draws and the algorithm. Policies and decision rules are understood to give measurable random quantities in these expectations.

## Depends on

- [Measurable function](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- J. Langford and T. Zhang, [*The Epoch-Greedy Algorithm for Multi-armed Bandits with Side Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/4b04a686b0ad13dce35fa99fa4161c65-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), Definitions 2.1 to 2.3, PDF pp. 2-3.
