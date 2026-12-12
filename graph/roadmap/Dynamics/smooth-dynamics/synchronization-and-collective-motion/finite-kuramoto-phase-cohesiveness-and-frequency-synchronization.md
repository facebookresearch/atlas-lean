# Finite-N Kuramoto phase cohesiveness and frequency synchronization

In the all-to-all finite-$N$ Kuramoto model with $N \ge 2$ and frequency spread $D(\omega) = \max_{i,j}|\omega_i - \omega_j|$, if $K > D(\omega)/\sin\gamma$ for some $\gamma \in (0, \pi/2)$, the phase-cohesive arc $\Delta(\gamma)$, the set of phases with $|\theta_i - \theta_j| \le \gamma$ for all $i, j$, is positively invariant — every solution starting in $\Delta(\gamma)$ stays in $\Delta(\gamma)$ for $t \ge 0$ — and every trajectory inside converges exponentially to a phase-locked state: there exist a common frequency $\Omega$ and offsets $\varphi$ with $\omega_i + \frac{K}{N}\sum_{j=1}^{N} \sin(\varphi_j - \varphi_i) = \Omega$ for all $i$, and constants $C \ge 0$, $\lambda > 0$ such that $|\theta_i(t) - \Omega t - \varphi_i| \le C e^{-\lambda t}$ for all $t \ge 0$ and $i$, in real distance in the co-rotating frame.

## Statement

Let $N \ge 2$, $\omega \in \mathbb{R}^N$, $D(\omega) = \max_{1 \le i, j \le N} |\omega_i - \omega_j|$, and $\gamma \in (0, \pi/2)$. Assume the coupling satisfies

$$
K > \frac{D(\omega)}{\sin\gamma}.
$$

Define the closed phase-cohesive region

$$
\Delta(\gamma) = \bigl\{\theta \in \mathbb{R}^N : \max_{1 \le i, j \le N} |\theta_i - \theta_j| \le \gamma\bigr\}.
$$

Let $\theta : \mathbb{R} \to \mathbb{R}^N$ be a solution of the all-to-all Kuramoto model $\dot{\theta}_i(t) = \omega_i + \frac{K}{N}\sum_{j=1}^{N} \sin(\theta_j(t) - \theta_i(t))$, $i = 1, \dots, N$, for all $t \in \mathbb{R}$.

Then:

1. (**Positive invariance of $\Delta(\gamma)$.**) If $\theta(0) \in \Delta(\gamma)$, then $\theta(t) \in \Delta(\gamma)$ for all $t \ge 0$.
2. (**Exponential convergence to a phase-locked state.**) If $\theta(0) \in \Delta(\gamma)$, there exist $\Omega \in \mathbb{R}$ and $\varphi \in \mathbb{R}^N$ with $\omega_i + \frac{K}{N}\sum_{j=1}^{N} \sin(\varphi_j - \varphi_i) = \Omega$ for every $i$, and constants $C \ge 0$ and $\lambda > 0$ such that $|\theta_i(t) - \Omega t - \varphi_i| \le C e^{-\lambda t}$ for all $t \ge 0$ and every $i$.

## Sources

- N. Chopra and M. W. Spong, ["On exponential synchronization of Kuramoto oscillators"](https://doi.org/10.1109/TAC.2008.2007884), *IEEE Transactions on Automatic Control* 54 (2009), no. 2, 353–357 (exponential synchronization for all-to-all Kuramoto oscillators).
- F. Dörfler and F. Bullo, ["On the critical coupling for Kuramoto oscillators"](https://doi.org/10.1137/10081530X), *SIAM Journal on Applied Dynamical Systems* 10 (2011), no. 3, 1070–1099, Theorem 4.1.
- S.-Y. Ha, T. Ha, and J.-H. Kim, ["On the complete synchronization of the Kuramoto phase model"](https://doi.org/10.1016/j.physd.2010.05.003), *Physica D* 239 (2010), no. 17, 1692–1700.
