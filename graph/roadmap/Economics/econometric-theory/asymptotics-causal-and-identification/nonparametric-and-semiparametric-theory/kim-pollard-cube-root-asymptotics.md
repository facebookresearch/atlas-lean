# Kim-Pollard cube-root asymptotics

M-estimators of nonsmooth criteria whose population criterion is twice differentiable and whose local envelopes shrink linearly converge at the cube-root rate to the argmax of a Gaussian process with quadratic drift; maximum score is the leading example.

**Setting.** Let $\xi_1,\xi_2,\dots$ be i.i.d. with law $P$, $\Theta\subset\mathbb{R}^d$, and $g(\cdot,\theta)$ with $g(\cdot,\theta_0)=0$. Let $\theta_n$ satisfy $P_ng(\cdot,\theta_n)\ge\sup_\theta P_ng(\cdot,\theta)-o_p(n^{-2/3})$. Assume: (i) $\theta_n\to\theta_0$ in probability; (ii) $\theta_0$ is an interior unique maximizer of $Pg(\cdot,\theta)$; (iii) $Pg(\cdot,\theta)$ is twice differentiable at $\theta_0$ with Hessian $-V$, $V$ positive definite; (iv) $H(s,t)=\lim_{\alpha\to\infty}\alpha Pg(\cdot,\theta_0+s/\alpha)g(\cdot,\theta_0+t/\alpha)$ exists and $\alpha Pg(\cdot,\theta_0+t/\alpha)^2\mathbf{1}\{\lvert g(\cdot,\theta_0+t/\alpha)\rvert>\epsilon\alpha\}\to 0$ for each $\epsilon>0$; (v) the classes $\{g(\cdot,\theta):\lvert\theta-\theta_0\rvert\le R\}$ are uniformly manageable with envelopes $G_R$, $PG_R^2=O(R)$ and $PG_R^2\mathbf{1}\{G_R>\eta/R\}=o(R)$ as $R\to 0$; (vi) $P\lvert g(\cdot,\theta_1)-g(\cdot,\theta_2)\rvert=O(\lvert\theta_1-\theta_2\rvert)$ near $\theta_0$.

**Theorem (Kim and Pollard 1990).** Assume in addition that the centered Gaussian limit has nondegenerate increments, i.e. $H(s,s)+H(t,t)-2H(s,t)>0$ for $s\ne t$, or otherwise verify almost-sure uniqueness of the limiting argmax. Then

$$
n^{1/3}(\theta_n-\theta_0)\xrightarrow{d}\arg\max_{t\in\mathbb{R}^d}Z(t),
$$

where $Z$ is a Gaussian process with continuous paths, mean $-\tfrac12t^\top Vt$ and covariance kernel $H$, which has a unique maximum almost surely. With $g(\cdot,\theta)=(2y-1)(\mathbf{1}\{x^\top\theta\ge 0\}-\mathbf{1}\{x^\top\theta_0\ge 0\})$ under smoothness conditions this gives the cube-root limit of the maximum score estimator.

## Depends on

- [Single-index and semiparametric binary response models](single-index-binary-response-model.md)

## Proof depends on

- [Manski maximum score identification and consistency](manski-maximum-score-consistency.md)

## Expansion

- Use the maximal inequality for manageable classes to show $\theta_n-\theta_0=O_p(n^{-1/3})$.
- Prove weak convergence of the localized process $n^{2/3}P_ng(\cdot,\theta_0+tn^{-1/3})$ to $Z$ on compacta.
- Apply the argmax continuous mapping theorem, using uniqueness of the maximizer of $Z$.

## Sources

- J. Kim and D. Pollard (1990), [Cube Root Asymptotics](https://doi.org/10.1214/aos/1176347498), The Annals of Statistics 18(1), 191-219.
