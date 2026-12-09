# Finite-N Kuramoto phase cohesiveness and frequency synchronization

In the all-to-all finite-$N$ Kuramoto model with $N \ge 2$ and frequency spread $D(\omega) = \max_{i,j}|\omega_i - \omega_j|$, if $K > D(\omega)/\sin\gamma$ for some $\gamma \in (0, \pi/2)$, the phase-cohesive arc $\Delta(\gamma)$, the set of phases with $|\theta_i - \theta_j| \le \gamma$ for all $i, j$, is positively invariant — every solution starting in $\Delta(\gamma)$ stays in $\Delta(\gamma)$ for $t \ge 0$ — and every trajectory inside converges exponentially to a phase-locked state: there exist a common frequency $\Omega$ and offsets $\varphi$ with zero velocity mismatch for all $i$, and constants $C \ge 0$, $\lambda > 0$ such that $|\theta_i(t) - \Omega t - \varphi_i| \le C e^{-\lambda t}$ for all $t \ge 0$ and $i$, in real distance in the co-rotating frame.

## Statement

Let $N \ge 2$, $\omega \in \mathbb{R}^N$, $D(\omega) = \max_{1 \le i, j \le N} |\omega_i - \omega_j|$, and $\gamma \in (0, \pi/2)$. Assume the coupling satisfies

$$
K > \frac{D(\omega)}{\sin\gamma}.
$$

Define the closed phase-cohesive region

$$
\Delta(\gamma) = \bigl\{\theta \in \mathbb{R}^N : \max_{1 \le i, j \le N} |\theta_i - \theta_j| \le \gamma\bigr\}.
$$

Then:

1. (**Positive invariance of $\Delta(\gamma)$.**) If $\theta(0) \in \Delta(\gamma)$, then $\theta(t) \in \Delta(\gamma)$ for all $t \ge 0$.
2. (**Exponential frequency synchronization and phase locking.**) For every initial state $\theta(0) \in \Delta(\gamma)$, the trajectory converges exponentially as $t \to \infty$ to a locally exponentially stable phase-locked orbit $\theta^*(t) = \theta^* + \bar{\omega} t\, \mathbf{1}$ with $\theta^* \in \Delta(\gamma)$, satisfying $\lim_{t \to \infty} \dot{\theta}_i(t) = \bar{\omega}$ for every $i \in \{1, \dots, N\}$.

In particular, for $N = 2$ and $\gamma \uparrow \pi/2$, the condition $K > D(\omega)$ matches the sharp two-oscillator threshold $K_c = |\omega_1 - \omega_2|$.

## Proof idea

At any time $t$ where the phase diameter $d(t) = \max_i \theta_i(t) - \min_j \theta_j(t)$ equals $\gamma$, choose $M, m$ achieving the maximum and minimum. Subtracting their ODEs and applying the sum-to-product identity to $\sin(\theta_j - \theta_M) - \sin(\theta_j - \theta_m)$ gives, since $|\theta_j - (\theta_M + \theta_m)/2| \le \gamma/2$,

$$
\dot{\theta}_M - \dot{\theta}_m \le D(\omega) - \frac{K}{N} \sum_{j=1}^N 2\sin\!\left(\frac{\gamma}{2}\right)\cos\!\left(\frac{\gamma}{2}\right) = D(\omega) - K\sin\gamma < 0,
$$

proving positive invariance of $\Delta(\gamma)$. Inside $\Delta(\gamma)$ with $\gamma < \pi/2$, every pairwise cosine satisfies $\cos(\theta_j - \theta_i) \ge \cos\gamma > 0$, so the Kuramoto dynamics in the co-rotating frame is the negative gradient flow of the potential

$$
U(\theta) = -\sum_{i=1}^N (\omega_i - \bar{\omega})\theta_i - \frac{K}{2N}\sum_{i,j=1}^N \cos(\theta_j - \theta_i),
$$

which is strictly convex transverse to $\mathbf{1}$, yielding unique phase locking and exponential convergence at rate at least $K\cos\gamma$.

## Expansion

Statement prerequisites:

- [Finite-N Kuramoto oscillator model](finite-kuramoto-model.md)

Proof prerequisites:

- [Finite-N Kuramoto oscillator model](finite-kuramoto-model.md)
- [LaSalle's invariance principle](../lasalle-s-invariance-principle/lasalle.md)

## Sources

- N. Chopra and M. W. Spong, ["On exponential synchronization of Kuramoto oscillators"](https://doi.org/10.1109/TAC.2008.2007884), *IEEE Transactions on Automatic Control* 54 (2009), no. 2, 353–357 (exponential synchronization for all-to-all Kuramoto oscillators).
- F. Dörfler and F. Bullo, ["On the critical coupling for Kuramoto oscillators"](https://doi.org/10.1137/10081530X), *SIAM Journal on Applied Dynamical Systems* 10 (2011), no. 3, 1070–1099, Theorem 4.1.
- S.-Y. Ha, T. Ha, and J.-H. Kim, ["On the complete synchronization of the Kuramoto phase model"](https://doi.org/10.1016/j.physd.2010.05.003), *Physica D* 239 (2010), no. 17, 1692–1700.
