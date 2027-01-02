# Optimistic version-space algorithm for linear combinations of base models

**Setting.** Let $\mathcal S$ and $\mathcal A$ be finite sets and $H\ge1$. An episodic MDP $(\mathcal S,\mathcal A,P,R,H,P_1)$ has a transition kernel $P:\mathcal S\times\mathcal A\to\Delta(\mathcal S)$, a reward law $R:\mathcal S\times\mathcal A\to\Delta([0,1])$, horizon $H$ and initial distribution $P_1$. The learner is given base models $M_1,\dots,M_K$ sharing $\mathcal S,\mathcal A,H,P_1$ and differing in $(P^k,R^k)$, and a feature map $\phi:\mathcal S\times\mathcal A\to\Delta_{d-1}$, the probability simplex in $\mathbb R^d$. For $W$ in the [parameter set](../combination-params.md) $\mathcal W_0$, the model $M(W)$ has the laws $P^W(\cdot\mid s,a)=\sum_{k=1}^K[W\phi(s,a)]_kP^k(\cdot\mid s,a)$ and $R^W(\cdot\mid s,a)=\sum_{k=1}^K[W\phi(s,a)]_kR^k(\cdot\mid s,a)$, the [linear combinations of the base laws with feature-dependent weights](linear-combination-of-base-models.md), which are [probability laws](../is-probability-measure-combined-law.md). The *approximation error* of the models $M(W)$ for the true environment $M^\ast=(P^\ast,R^\ast)$ is

$$
\theta=\min_{W\in\mathcal W_0}\sup_{(s,a)}\Bigl(\lVert P^\ast(\cdot\mid s,a)-P^W(\cdot\mid s,a)\rVert_1+\lVert R^\ast(\cdot\mid s,a)-R^W(\cdot\mid s,a)\rVert_1\Bigr),
$$

attained at $W^\ast$ ([approximation error of a linear combination of base models](../combination-error.md); for $K\ge1$ the minimum [is attained](../exists-is-min-on-combination-objective.md)). Assume that for $M^\ast$ and for every $M(W)$ the total reward $\sum_{h=1}^Hr_h$ is in $[0,1]$ almost surely, for every policy and every initial state. For the $M(W)$ this [does not follow from the same bound for the base models](../exists-not-is-normalized-episodic-mdp-co.md).

For $W\in\mathcal W_0$ let $V_{W,h}$ be the optimal value function of $M(W)$ at step $h$, with $V_{W,H+1}=0$, let $\pi_W$ be a deterministic optimal policy of $M(W)$, and $v_W=\mathbb E_{s\sim P_1}V_{W,1}(s)$. For a policy $\pi$ let $v^\pi$ be its value in $M^\ast$, and let $v^\ast$ be the optimal value of $M^\ast$. Let $\bar V_{W,h}(s,a)\in\mathbb R^K$ be the vector with the entries

$$
[\bar V_{W,h}(s,a)]_k=\mathbb E_{M_k}\bigl[r+V_{W,h+1}(s')\mid s,a\bigr].
$$

For $W\in\mathcal W_0$ and a trajectory $(s_1,a_1,r_1,\dots,s_H,a_H,r_H,s_{H+1})$ put

$$
\zeta_W=\sum_{h=1}^H\bar V_{W,h}(s_h,a_h)\,\phi(s_h,a_h)^{\mathsf T}\in\mathbb R^{K\times d},\qquad
\eta_W=\sum_{h=1}^H\bigl(r_h+V_{W,h+1}(s_{h+1})\bigr),
$$

and let $Z_W$ and $y_W$ be the expectations of $\zeta_W$ and $\eta_W$ for a trajectory of $\pi_W$ in $M^\ast$. For matrices write $\langle A,B\rangle=\sum_{k,j}A_{kj}B_{kj}$.

**Algorithm.** The input is $\varepsilon\in(0,1]$, $\theta$ and two integers $n_{\mathrm{eval}},n\ge1$. For $t=1,2,\dots$, starting with the version space $\mathcal W_0$:

1. Choose $W_t\in\mathcal W_{t-1}$ with the largest value of $v_W$, and put $\pi_t=\pi_{W_t}$.
2. Run $\pi_t$ for $n_{\mathrm{eval}}$ new trajectories in $M^\ast$, and let $\hat v_t$ be the average of their total rewards. If $v_{W_t}-\hat v_t\le\frac34\varepsilon+(3\sqrt{dK}+1)H\theta$, stop and return $\pi_t$.
3. Run $\pi_t$ for $n$ new trajectories in $M^\ast$, and let $\hat Z_t$ and $\hat y_t$ be the averages of $\zeta_{W_t}$ and $\eta_{W_t}$ over them. Put

$$
\mathcal W_t=\Bigl\{W\in\mathcal W_{t-1}:\bigl|\hat y_t-\langle W,\hat Z_t\rangle\bigr|\le\frac{\varepsilon}{12\sqrt{dK}}+H\theta\Bigr\}.
$$

Step 1 is an optimization over the version space. The algorithm takes it as given that this step, the policies $\pi_W$ and the vectors $\bar V_{W,h}(s,a)$ can be computed.

## Depends on

- [Linear combination of base models with feature-dependent weights](linear-combination-of-base-models.md)
- [Parameter set of a linear combination of base models](../combination-params.md)
- [Laws of a linear combination of base models are probability measures](../is-probability-measure-combined-law.md)
- [Linear combinations of base models need not keep the total reward in the unit interval](../exists-not-is-normalized-episodic-mdp-co.md)
- [Approximation error of a linear combination of base models](../combination-error.md)
- [Approximation error of a linear combination of base models is attained](../exists-is-min-on-combination-objective.md)
- [Episodic MDP with total reward in the unit interval](../is-normalized-episodic-mdp.md)

## Proof depends on

None.

## Expansion

First compare the algorithm with the cited one. A formal version has the trajectories as independent random variables given the past, and fixes a rule for the choices of $W_t$ and $\pi_W$.

## Remarks

The source's claims beyond the statement above. Modi, Jiang, Tewari and Singh write in Algorithm 1 the reward $r_{h+1}$ in the definition of $\hat y_t$, while their Equations (9)–(10) have $r_h$, as here (not read; unverified). They know no efficient implementation of step 1, even for finite state and action spaces, since it is a bilinear and non-convex problem (computational discussion after Assumption 4.4; not read; unverified).

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, "Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles", AISTATS 2020, PMLR 108:2010–2020, in the numbering of arXiv:1910.10597v1, Algorithm 1 and Assumption 4.4 (not read; unverified), for the algorithm.
- The form of the setting and of the algorithm is defined here.
