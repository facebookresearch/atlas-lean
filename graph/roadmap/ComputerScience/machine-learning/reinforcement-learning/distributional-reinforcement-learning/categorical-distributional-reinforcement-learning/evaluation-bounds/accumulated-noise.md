# Accumulated sampling noise after a restart

Run [categorical policy evaluation with mixture updates](../categorical-evaluation-with-mixture-updates.md) on finite state and action sets, with a stationary policy $\pi$, discount $0\leq\gamma<1$, and a grid $z_1<\cdots<z_K$ with $K\geq2$. Let $\eta_t$ be the collection of estimated return laws at time $t$ and $q_t$ the sampled state–action pair. At $q_t$, let $N_t$ be the sampled projected target minus its projected Bellman update, in that order, as in the [sampling-noise lemma](../sampled-categorical-target-is-unbiased.md).

Starting at time $s\geq0$, the accumulated noise $W_t(q)$ at each pair $q$ is a [signed measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Defs.lean#L62 "MeasureTheory.SignedMeasure") on the grid. Set $W_s(q)=0$ (the zero measure). For $t\geq s$, leave $W_{t+1}(q)=W_t(q)$ for $q\ne q_t$; at the sampled pair, use its step size $\alpha_t(q_t)\in[0,1]$ and set

$$
W_{t+1}(q_t)=(1-\alpha_t(q_t))W_t(q_t)+\alpha_t(q_t)N_t.
$$

## Depends on

- [Sample-based categorical mixture update](../categorical-evaluation-with-mixture-updates.md)
- [Noise in the projected categorical target](../sampled-categorical-target-is-unbiased.md)

## Proof depends on

None.

## Sources

- M. Rowland et al., [*An Analysis of Categorical Distributional Reinforcement Learning*](https://proceedings.mlr.press/v84/rowland18a.html), AISTATS 2018, §4.3, equation (9) and Lemma 4; [supplement](https://proceedings.mlr.press/v84/rowland18a/rowland18a-supp.pdf), §9.3, equation (14).
