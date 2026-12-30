# Posterior regret and information identities for Thompson sampling

In the finite Bayesian decision model, fix an integer round $t\ge 1$ under Thompson sampling. Write $\alpha_a=\mathbb P_t(A^*=a)$ and $S=\{a\in\mathcal A:\alpha_a>0\}$. For $a,b\in S$, put $Q_a=\mathcal L_t(Y_{t,a})$ and $Q_{a\mid b}=\mathcal L_t(Y_{t,a}\mid A^*=b)$, where $\mathcal L_t$ denotes law under the posterior given the history. Define $\Delta_{ab}=\int R\,dQ_{a\mid b}-\int R\,dQ_a$. Write $D(P\|Q)=\int\log(dP/dQ)\,dP$ for KL divergence when $P$ is absolutely continuous with respect to $Q$. The mixture formula $Q_a=\sum_{b\in S}\alpha_b Q_{a\mid b}$ ensures that every divergence below is defined and finite: $Q_a$ dominates $\alpha_b Q_{a\mid b}$.

Almost surely, the posterior expected reward gap $\delta_t$ and information gain $g_t$ are

$$
\delta_t=\sum_{a\in S}\alpha_a\Delta_{aa},\qquad
 g_t=\sum_{a\in S}\alpha_a I_t(A^*;Y_{t,a})=\sum_{a,b\in S}\alpha_a\alpha_b D(Q_{a\mid b}\|Q_a).
$$

The restriction to $S$ avoids conditioning on zero-probability events.

## Proof

Under the posterior law, the chosen action is independent of $(A^*,Y_t)$, so it reveals no information about $A^*$. Given $A_t=a$, the selected outcome is $Y_{t,a}$ and its joint law with $A^*$ is unchanged. The mutual-information chain rule therefore gives the average of $I_t(A^*;Y_{t,a})$ with weights $\mathbb P_t(A_t=a)=\alpha_a$. The KL form of mutual information gives the double sum. For regret, condition the benchmark reward on $A^*=a$ and the played reward on $A_t=a$. Both averages use the same weights by probability matching; independence replaces the played reward's conditional mean with its unconditional posterior mean at $a$.

## Depends on

- [Posterior information ratio](posterior-information-ratio.md)

## Proof depends on

- [Posterior information ratio](posterior-information-ratio.md) (posterior independence and probability matching)

## Sources

- D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of Machine Learning Research 17(68), 2016, §6.1, Proposition 2, pp. 14–15; §3, Facts 5–6 and 8, pp. 9–10. [Published paper](https://jmlr.org/papers/volume17/14-087/14-087.pdf)
