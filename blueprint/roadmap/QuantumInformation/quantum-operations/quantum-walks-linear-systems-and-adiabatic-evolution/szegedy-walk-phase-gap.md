# Phase gap of the Szegedy walk

For an ergodic reversible Markov chain with eigenvalue gap $\delta$, the Szegedy walk has phase gap at least $2\sqrt{\delta}$.

Let $P, Q$ be row-stochastic matrices on a finite nonempty state space $X$, let $A, B : \mathbb{C}^X \to \mathbb{C}^X \otimes \mathbb{C}^X$ be the Szegedy isometries, and define the *discriminant matrix* $D = A^\dagger B \in M_X(\mathbb{R})$ with entries

$$
D_{xy} = \sqrt{P_{xy} Q_{yx}}.
$$

When $P = Q$ is reversible with strictly positive stationary distribution $\pi$ ($\pi_x P_{xy} = \pi_y P_{yx}$), $D = \operatorname{diag}(\sqrt{\pi})\, P\, \operatorname{diag}(\sqrt{\pi})^{-1}$ is real symmetric and similar to $P$, so its eigenvalues coincide with those of $P$ and lie in $[-1, 1]$.

**Theorem.** (Magniez–Nayak–Roland–Santha 2011, Section 3.3) For an ergodic reversible Markov chain $P$ with absolute spectral gap $\delta = 1 - \max_{\lambda \ne 1}|\lambda| \in (0, 1]$, every eigenvalue $e^{\pm 2i\theta_k} \ne 1$ of $W_P$ on $\operatorname{ran}(A) + \operatorname{ran}(B)$ has $2\theta_k \ge 2\sqrt{\delta}$, so the phase gap of $W_P$ satisfies $\Delta(W_P) \ge 2\sqrt{\delta}$.

## Proof sketch

For a singular value $\sigma_k = \cos(\theta_k) \le 1 - \delta$, $\theta_k \ge \sin(\theta_k) = \sqrt{1 - \sigma_k^2} \ge \sqrt{\delta}$.

## Depends on

- [Szegedy discriminant spectral mapping theorem](szegedy-spectral-mapping-theorem.md)

## Proof depends on

- [Szegedy discriminant spectral mapping theorem](szegedy-spectral-mapping-theorem.md)

## Sources

- F. Magniez, A. Nayak, J. Roland and M. Santha, *Search via quantum walk*, SIAM J. Comput. 40 (2011), 142–164, Section 3.3 (numbered as in arXiv:quant-ph/0608026). <https://doi.org/10.1137/090745854>
