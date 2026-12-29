# Optimistic version-space algorithm for linear combinations of base models

**Setting.** Take base models $M_1,\dots,M_K$, a feature map $\phi$, the parameter set $\mathcal W_0$, the models $M(W)$ and the true environment $M^\ast$ with approximation error $\theta$, attained at $W^\ast$, as on the page on [linear combinations of base models](linear-combination-of-base-models.md), with finite sets $\mathcal S$ and $\mathcal A$ and horizon $H\ge1$. Assume that for $M^\ast$ and for every $M(W)$ the total reward $\sum_{h=1}^Hr_h$ is in $[0,1]$ almost surely, for every policy and every initial state.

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

- [Linear combination of base models](linear-combination-of-base-models.md)

## Proof depends on

None.

## Expansion

First compare the algorithm with the cited one. A formal version has the trajectories as independent random variables given the past, and fixes a rule for the choices of $W_t$ and $\pi_W$.

## Remarks

The source's claims beyond the statement above. Modi, Jiang, Tewari and Singh write in Algorithm 1 the reward $r_{h+1}$ in the definition of $\hat y_t$, while their Equations (9)–(10) have $r_h$, as here (not read; unverified). They know no efficient implementation of step 1, even for finite state and action spaces, since it is a bilinear and non-convex problem (computational discussion after Assumption 4.4; not read; unverified).

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, "Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles", AISTATS 2020, PMLR 108:2010–2020, in the numbering of arXiv:1910.10597v1, Algorithm 1 and Assumption 4.4 (not read; unverified), for the algorithm.
- The form of the setting and of the algorithm is defined here.
