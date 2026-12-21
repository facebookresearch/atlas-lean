# Tracking the best expert with fixed share

The Fixed-Share algorithm, which mixes a small fraction of weight uniformly after each exponential-weights update, competes with the best sequence of experts that switches a bounded number of times.

**Theorem (tracking the best expert).** Consider prediction with $N$ experts over $T$ rounds with a loss that is $\eta$-mixable (or exp-concave) with values in $[0, \infty)$. The Fixed-Share algorithm with parameter $\alpha \in (0, 1)$ keeps weights $v_{i,t}$, updates $\tilde v_{i,t} = v_{i,t} e^{-\eta \ell_{i,t}}$, and then shares

$$
v_{i,t+1} = (1 - \alpha) \frac{\tilde v_{i,t}}{\sum_j \tilde v_{j,t}} + \frac{\alpha}{N},
$$

predicting from the normalized weights by the aggregating rule. For every partition of $\{1, \dots, T\}$ into $k + 1$ consecutive segments and every assignment of one expert to each segment, with $L^{\mathrm{seg}}$ the total loss of that switching sequence, the cumulative loss of the algorithm satisfies

$$
L_T \le L^{\mathrm{seg}} + \frac{1}{\eta} \Bigl( (k + 1) \ln N + k \ln \frac{1}{\alpha} + (T - k - 1) \ln \frac{1}{1 - \alpha} \Bigr).
$$

For $T \ge 2$ and $0 < k < T - 1$, the choice $\alpha = k/(T - 1) \in (0, 1)$ gives at most $L^{\mathrm{seg}} + \frac1\eta \bigl( (k+1) \ln N + k \ln \frac{T-1}{k} + k \bigr)$. At the endpoints the formula is replaced by the corresponding boundary algorithms: for $k = 0$, exponential weights without sharing ($\alpha = 0$) gives $L_T \le L^{\mathrm{seg}} + \frac{\ln N}{\eta}$, and for $k = T - 1$, a switch at every round, the bound with any fixed $\alpha \in (0, 1)$ applies as stated.

## Expansion

Fixed-Share is exponential weights over the set of all expert sequences with a prior that switches with probability $\alpha$ at each step, implemented efficiently because the prior is a Markov chain on experts. The bound follows from the aggregating-algorithm analysis applied to that prior: the loss is at most the loss of any sequence plus $-\frac1\eta \ln$ of its prior probability, which is $\frac1N \bigl(\frac{\alpha}{N}\bigr)^k (1 - \alpha)^{T - k - 1}$ up to the sharing convention. Pages needed: the Markov switching prior, the equivalence of Fixed-Share with exponential weights over sequences, the prior-probability computation, and the tuning of $\alpha$.

## Depends on

- [No online algorithm competes with the best action sequence](../../../prediction-with-expert-advice/regret-in-the-experts-setting/dynamic-regret-lower-bound.md)

## Proof depends on

- [No online algorithm competes with the best action sequence](../../../prediction-with-expert-advice/regret-in-the-experts-setting/dynamic-regret-lower-bound.md)

## Sources

- M. Herbster and M. K. Warmuth, *Tracking the best expert*, Machine Learning 32(2), 151-178, 1998, loss bounds of the Fixed-Share algorithm. <https://doi.org/10.1023/A:1007424614876>
