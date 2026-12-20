# PAC bound for linearly combined model ensembles

With $K$ base models combined through $d$-dimensional simplex features, an optimistic version-space algorithm returns, with probability at least $1-\delta$, a policy within $\varepsilon + (3\sqrt{dK}+2)H\theta$ of optimal after $\tilde O\big(\frac{d^3K^2H^2}{\varepsilon^2}\log\frac{dKH}{\delta}\big)$ trajectories, independent of $|\mathcal{S}|$ and $|\mathcal{A}|$; it assumes an optimistic planning oracle.

**Setting.** Episodic MDPs $(\mathcal{S}, \mathcal{A}, P, R, H, P_1)$ have a transition kernel $P : \mathcal{S}\times\mathcal{A} \to \Delta(\mathcal{S})$, a reward law $R : \mathcal{S}\times\mathcal{A} \to \Delta([0,1])$, horizon $H$, initial distribution $P_1$, and total reward $\sum_{h=1}^H r_h \in [0,1]$ almost surely under every policy. The learner is given base models $M_1, \dots, M_K$ sharing $\mathcal{S}, \mathcal{A}, H, P_1$ and differing in $(P^k, R^k)$, and a feature map $\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$, the probability simplex in $\mathbb{R}^d$. For $W$ in the [parameter set](../combination-params.md) $\mathcal{W}_0$, the model $M(W)$ has the laws $P^W(\cdot \mid s,a) = \sum_{k=1}^{K} [W\phi(s,a)]_k\, P^k(\cdot \mid s,a)$ and $R^W(\cdot \mid s,a) = \sum_{k=1}^{K} [W\phi(s,a)]_k\, R^k(\cdot \mid s,a)$, the [linear combinations of the base laws with feature-dependent weights](linear-combination-of-base-models.md), which are [probability laws](../is-probability-measure-combined-law.md); when $\mathcal{S}$ and $\mathcal{A}$ are measurable spaces, the base transition laws are Markov kernels and the coordinates of $\phi$ are measurable, the transition laws of $M(W)$ form a [Markov kernel](../exists-is-markov-kernel-combined-law.md). This page assumes that the total reward of each $M(W)$ lies in $[0,1]$ almost surely under every policy, which [does not follow from that of the base models](../exists-not-is-normalized-episodic-mdp-co.md). The *approximation error* of the model class $\{M(W) : W \in \mathcal{W}_0\}$ for the true environment $M^\ast = (P^\ast, R^\ast)$ is

$$
\theta = \min_{W \in \mathcal{W}_0} \sup_{(s,a)} \Big( \lVert P^\ast(\cdot\mid s,a) - P^W(\cdot\mid s,a) \rVert_1 + \lVert R^\ast(\cdot\mid s,a) - R^W(\cdot\mid s,a) \rVert_1 \Big),
$$

attained at $W^\ast$ ([approximation error of a linear combination of base models](../combination-error.md); for $K \ge 1$ the minimum [is attained](../exists-is-min-on-combination-objective.md)). $v^\ast$ is the optimal value and $v^\pi = \mathbb{E}_{s\sim P_1}V^\pi_{M^\ast,1}(s)$.

**Algorithm.** Keep a version space $\mathcal{W}_t \subseteq \mathcal{W}_0$. In iteration $t$:

1. Pick the optimistic parameter $W_t = \arg\max_{W \in \mathcal{W}_{t-1}} v_W$ (an oracle call) and its optimal policy $\pi_t = \pi_{W_t}$.
2. Estimate $v^{\pi_t}$ by $\hat v_t$ from $n_{\mathrm{eval}}$ trajectories. Stop and output $\pi_t$ if $v_{W_t} - \hat v_t \le 3\varepsilon/4 + (3\sqrt{dK}+1)H\theta$.
3. Otherwise collect $n$ trajectories with $\pi_t$, form $\hat Z_t = \frac1n\sum_i\sum_h \bar V_{t,h}(s^{(i)}_h,a^{(i)}_h)\,\phi(s^{(i)}_h,a^{(i)}_h)^{\mathsf T}$ with $[\bar V_{t,h}(s,a)]_k = \mathbb{E}_{M_k}[r + V_{W_t,h+1}(s') \mid s,a]$, and the observed returns $\hat y_t = \frac1n\sum_i\sum_h \big(r^{(i)}_h + V_{W_t,h+1}(s^{(i)}_{h+1})\big)$. Algorithm 1 of the source prints $r^{(i)}_{h+1}$ here, an indexing slip: its trajectories end in $r^{(i)}_H$, and its estimate of the same target at $(s_h,a_h)$ uses $r_h + f_{t,h+1}(s_{h+1})$ (Eqs. (9)–(10) of arXiv:1910.10597v1). Keep the parameters with $|\hat y_t - \langle W, \hat Z_t\rangle| \le \varepsilon/(12\sqrt{dK}) + H\theta$.

**Theorem.** For $\varepsilon \in (0,1]$ and $\delta \in (0,1)$, run the algorithm with $n_{\mathrm{eval}} = \frac{32H^2}{\varepsilon^2}\log\frac{4T}{\delta}$ and $n = \frac{1800\,d^2KH^2}{\varepsilon^2}\log\frac{8dKT}{\delta}$, where $T = dK\log\frac{2\sqrt{2K}H}{\varepsilon}\big/\log\frac53$ bounds the number of iterations. Then with probability at least $1-\delta$ it terminates after at most

$$
\tilde O\Big(\frac{d^3K^2H^2}{\varepsilon^2}\log\frac{dKH}{\delta}\Big)
$$

trajectories and returns a policy whose value is at least $v^\ast - \varepsilon - (3\sqrt{dK}+2)H\theta$.

**Sample versus computation.** The bound counts real-environment trajectories only. The algorithm assumes an optimistic planning oracle over version spaces (Assumption 4.4) and the ability to compute $\pi_W$ and its values for any $W$. The source knows no efficient implementation of the optimistic step even for finite state-action spaces: it is a bilinear, non-convex problem.

## Depends on

- [Linear combination of base models with feature-dependent weights](linear-combination-of-base-models.md)
- [Parameter set of a linear combination of base models](../combination-params.md)
- [Laws of a linear combination of base models are probability measures](../is-probability-measure-combined-law.md)
- [Laws of a linear combination of base kernels form a Markov kernel](../exists-is-markov-kernel-combined-law.md)
- [Linear combinations of base models need not keep the total reward in the unit interval](../exists-not-is-normalized-episodic-mdp-co.md)
- [Approximation error of a linear combination of base models](../combination-error.md)
- [Approximation error of a linear combination of base models is attained](../exists-is-min-on-combination-objective.md)
- [Episodic MDP with total reward in the unit interval](../is-normalized-episodic-mdp.md)

## Proof depends on

- [Matrix Bernstein inequality, Hermitian case](../../../../../../Probability/concentration-inequalities/matrix-concentration-inequalities/matrix-bernstein.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Expansion

Explore or terminate: if the test in step 2 fails, a value decomposition shows that the true model and $W_t$ disagree substantially on the projected data. Because predictions are linear in $W$ through $\langle W, \hat Z_t\rangle$, the new constraint cuts deeply through the version space. A volume argument bounds the number of iterations by $O(dK\log(\sqrt K H/\varepsilon))$ (the source's Lemma A.7). It uses the volume reduction for minimum-volume enclosing ellipsoids (Lemma A.6, adapted from Jiang et al. 2017). The per-iteration sample sizes come from Hoeffding's inequality for the Monte Carlo value estimate $\hat v_t$ and for the return estimate $\hat y_t$ (Lemmas A.8 and A.9), and from Bernstein's inequality for each entry of $\hat Z_t$ with a union bound over its $dK$ entries (Lemma A.9). The additive $(3\sqrt{dK}+2)H\theta$ term includes a value loss of at most $2H\theta$ for the policy of the best model in the class (Corollary A.4).

A complete expansion adds pages for the episodic simulation lemma between two models (the source's Lemma A.2), the value decomposition behind explore-or-terminate (Lemmas A.1 and A.5), the volume reduction for minimum-volume enclosing ellipsoids (Lemma A.6, from Jiang et al. 2017), and the iteration bound it yields (Lemma A.7). The dimension-one case of the matrix Bernstein inequality, applied to centered summands divided by the sample size and to their negatives, gives the two-sided bound for each entry of $\hat Z_t$.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, "Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles", International Conference on Artificial Intelligence and Statistics (AISTATS 2020), PMLR 108:2010–2020. Numbers from arXiv:1910.10597v1: Algorithm 1, Theorem 4.1, Corollaries 4.2–4.3, Assumption 4.4 and the computational discussion, Appendix A (Lemmas A.1, A.5–A.9, Corollary A.4). <https://arxiv.org/abs/1910.10597v1>
