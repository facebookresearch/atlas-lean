# Confidence ellipsoid of regularized least squares

Let $d$ and $n$ be natural numbers, let $\theta^* \in \mathbb{R}^d$, and let actions $A_1, \dots, A_n$ and rewards
$X_1, \dots, X_n$ on a probability space $(\Omega, \mathbb{P})$ form a
[stochastic linear bandit](stochastic-linear-bandit.md) with parameter $\theta^*$, horizon $n$ and action sets
$\mathcal{A}_1, \dots, \mathcal{A}_n \subseteq \mathbb{R}^d$. Let $\lambda > 0$, and for $0 \le t \le n$ let

$$V_t = \lambda I + \sum_{s=1}^t A_s A_s^{\mathsf T}, \qquad \hat\theta_t = V_t^{-1} \sum_{s=1}^t X_s A_s,$$

the [Gram matrix](elliptical-gram.md) of the first $t$ actions, from $V_0 = \lambda I$, and the regularized
least-squares estimate. Then for every $\delta > 0$, with probability at least $1 - \delta$, for every
$t \in \{0, 1, \dots, n\}$,

$$\lVert \hat\theta_t - \theta^* \rVert_{V_t} < \sqrt{\lambda}\, \lVert \theta^* \rVert_2
+ \sqrt{2 \log \frac{1}{\delta} + \log \frac{\det V_t}{\lambda^d}},$$

where $\lVert u \rVert_{V} = (u^{\mathsf T} V u)^{1/2}$, $\log$ is the
[real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
and $\sqrt{\cdot}$ the
[real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md).

## Remarks

The source's claims beyond the statement above. Lattimore and Szepesvári, the second claim of Theorem 20.5 (p. 260): "if $\lVert \theta^* \rVert_2 \le m_2$, then $\mathbb{P}(\text{exists } t \in \mathbb{N}^+ : \theta^* \notin C_t) \le \delta$ with $C_t = \{\theta \in \mathbb{R}^d : \lVert \hat\theta_{t-1} - \theta \rVert_{V_{t-1}(\lambda)} < m_2 \sqrt{\lambda} + (2 \log(1/\delta) + \log(\det V_{t-1}(\lambda) / \lambda^d))^{1/2}\}$". Section 20.1 (p. 256): "We have now dropped the assumption that $(A_t)_{t=1}^\infty$ are fixed in advance". Eq. (20.9), Note 1 of Section 20.2 (p. 261): "When $\lVert A_t \rVert_2 \le L$ is assumed, then $\det V_t(\lambda) / \lambda^d \le (\operatorname{trace} V_t(\lambda) / (\lambda d))^d \le (1 + n L^2 / (\lambda d))^d$".

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 20.1:
  the assumptions with Eq. (20.4) (p. 256), Theorems 20.4 and 20.5 and the proof of Theorem 20.5 (p. 260), and
  Note 1 of Section 20.2 with Eq. (20.9) (p. 261). The source states the bound for all $t \in \mathbb{N}$, for an infinite sequence of rounds, and for $\delta \in (0, 1)$; the horizon $n$ and the range $\delta > 0$ of the statement above are introduced here. <https://tor-lattimore.com/downloads/book/book.pdf>
- Y. Abbasi-Yadkori, D. Pál and Cs. Szepesvári, "Improved Algorithms for Linear Stochastic Bandits", Advances in Neural
  Information Processing Systems 24 (NIPS 2011), Theorem 2.
  <https://proceedings.neurips.cc/paper_files/paper/2011/file/e1d5be1c7f2f456670de3d53c7b54f4a-Paper.pdf>
