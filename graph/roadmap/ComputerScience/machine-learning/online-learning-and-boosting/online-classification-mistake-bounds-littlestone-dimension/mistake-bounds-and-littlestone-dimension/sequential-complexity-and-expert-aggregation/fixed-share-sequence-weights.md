# Fixed-Share weights are marginals of exponential weights on sequences

Fix integers $N,T\ge 1$, a learning rate $\eta>0$ and a share rate $0<\alpha<1$. On round $t$ expert $i\in E=\{1,\ldots,N\}$ predicts $x_{i,t}$ in a convex prediction space $X$. For outcome $y_t\in Y$ write $\ell_{i,t}=\ell(x_{i,t},y_t)$, where $\ell:X\times Y\to\mathbb R$ is $\eta$-exp-concave: $x\mapsto e^{-\eta\ell(x,y)}$ is concave on $X$ for each $y\in Y$.

Regard each $a\in E^T$ as an expert predicting $x_{a_t,t}$ on round $t$. Its unnormalized weight just before that round, starting from the Fixed-Share Markov prior $\pi_\alpha$, is

$$
W_t(a)=\pi_\alpha(a)\exp\left(-\eta\sum_{r=1}^{t-1}\ell_{a_r,r}\right).
$$

Start instead with $v_{i,1}=1/N$ and update for $1\le t<T$ by

$$
v_{i,t+1}=(1-\alpha)\frac{v_{i,t}e^{-\eta\ell_{i,t}}}{\sum_{j\in E}v_{j,t}e^{-\eta\ell_{j,t}}}+\frac{\alpha}{N}.
$$

For every $1\le t\le T$ and every $i\in E$, the Fixed-Share weight equals the total normalized weight of sequences currently using $i$:

$$
v_{i,t}=\frac{\sum_{a\in E^T:\,a_t=i} W_t(a)}{\sum_{a\in E^T} W_t(a)}.
$$

The two weighted-mean forecasts therefore coincide:

$$
\sum_{i\in E} v_{i,t}x_{i,t} = \frac{\sum_{a\in E^T} W_t(a)x_{a_t,t}}{\sum_{a\in E^T} W_t(a)}.
$$

## Depends on

- [The Fixed-Share Markov prior on expert sequences](fixed-share-markov-prior.md)
- [Hedge weights after a sequence of rounds](../../../prediction-with-expert-advice/hedge-algorithm/weights.md)
- [Total loss of an expert](../../../prediction-with-expert-advice/hedge-algorithm/expert-loss.md)
- [Convex set](../../../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

- [Closed form of the Hedge weights](../../../prediction-with-expert-advice/hedge-algorithm/weights-apply.md)

## Sources

- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, §2, Assumption 1 and (1) (PDF pp. 3–4), §5.1, Algorithm 2 and Lemma 4 (PDF p. 10), and Appendix C, proof of Lemma 4 through (38) and the normalized update, then Corollary 11 (PDF pp. 19–20, Fixed-Share instance).
