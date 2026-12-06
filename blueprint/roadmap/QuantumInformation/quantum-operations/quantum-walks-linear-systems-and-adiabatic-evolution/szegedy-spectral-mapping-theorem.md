# Szegedy discriminant spectral mapping theorem

For a finite Markov chain $P$ (or bipartite pair $(P, Q)$) with discriminant matrix $D_{xy} = \sqrt{P_{xy} Q_{yx}}$, the eigenvalues of the Szegedy walk operator $W = R_B R_A$ on $\operatorname{ran}(A) + \operatorname{ran}(B)$ are $e^{\pm 2i \arccos(\sigma_k)}$ for the singular values $\sigma_k \in [0, 1]$ of $D$, quadratically amplifying a classical spectral gap $\delta$ to a phase gap $\Delta_W \ge 2\sqrt{\delta}$.

Let $P, Q$ be row-stochastic matrices on a finite nonempty state space $X$, let $A, B : \mathbb{C}^X \to \mathbb{C}^X \otimes \mathbb{C}^X$ be the Szegedy isometries, and define the *discriminant matrix* $D = A^\dagger B \in M_X(\mathbb{R})$ with entries

$$
D_{xy} = \sqrt{P_{xy} Q_{yx}}.
$$

When $P = Q$ is reversible with strictly positive stationary distribution $\pi$ ($\pi_x P_{xy} = \pi_y P_{yx}$), $D = \operatorname{diag}(\sqrt{\pi})\, P\, \operatorname{diag}(\sqrt{\pi})^{-1}$ is real symmetric and similar to $P$, so its eigenvalues coincide with those of $P$ and lie in $[-1, 1]$.

**(1)** (Spectral decomposition) Let $D = \sum_{k=1}^{|X|} \sigma_k |u_k\rangle\langle v_k|$ be a singular value decomposition with $\sigma_k = \cos(\theta_k) \in [0, 1]$ and $\theta_k \in [0, \pi/2]$. Then $\operatorname{ran}(A) + \operatorname{ran}(B)$ decomposes into orthogonal $W$-invariant subspaces: for each $\sigma_k \in (0, 1)$, $\operatorname{span}\{A|u_k\rangle, B|v_k\rangle\}$ is a two-dimensional invariant subspace on which $W = R_B R_A$ has eigenvalues $e^{\pm 2i\theta_k}$; for $\sigma_k = 1$, $A|u_k\rangle = B|v_k\rangle$ is a $+1$ eigenvector of $W$; for $\sigma_k = 0$, $A|u_k\rangle$ and $B|v_k\rangle$ are $-1$ eigenvectors of $W$. On $(\operatorname{ran}(A) + \operatorname{ran}(B))^\perp$, $W$ acts as $+I$.

**(2)** (Quadratic spectral-gap amplification) For an ergodic reversible Markov chain $P$ with absolute spectral gap $\delta = 1 - \max_{\lambda \neq 1} |\lambda| \in (0, 1]$, every eigenvalue $e^{\pm 2i\theta_k} \neq 1$ of $W_P$ on $\operatorname{ran}(A) + \operatorname{ran}(B)$ has eigenphase $2\theta_k \in [2\arccos(1 - \delta),\, \pi]$, so the *quantum phase gap* satisfies

$$
\Delta(W_P) = \min_{\sigma_k < 1} 2\arccos(\sigma_k) \ge 2\sqrt{2\delta - \delta^2} \ge 2\sqrt{\delta}.
$$

## Proof sketch

Direct matrix calculation gives $A^\dagger B = D$ and $\|D\| \le 1$. Since $\Pi_A = A A^\dagger$ and $\Pi_B = B B^\dagger$, for each singular triple $(\sigma_k, |u_k\rangle, |v_k\rangle)$ we have $\Pi_A B|v_k\rangle = \sigma_k A|u_k\rangle$ and $\Pi_B A|u_k\rangle = \sigma_k B|v_k\rangle$. Restricting $R_B R_A = (2\Pi_B - I)(2\Pi_A - I)$ to $\operatorname{span}\{A|u_k\rangle, B|v_k\rangle\}$ yields a $2 \times 2$ matrix of trace $4\sigma_k^2 - 2 = 2\cos(2\theta_k)$ and determinant $1$, hence eigenvalues $e^{\pm 2i\theta_k}$. For $\sigma_k \le 1 - \delta$ ($\delta \in (0, 1]$), $\sin(\theta_k) = \sqrt{1 - \sigma_k^2} \ge \sqrt{1 - (1-\delta)^2} = \sqrt{2\delta - \delta^2} \ge \sqrt{\delta}$, and $\theta_k \ge \sin(\theta_k)$ gives $2\theta_k \ge 2\sqrt{\delta}$.

## Depends on

- [Szegedy quantum walk operator](szegedy-quantum-walk-operator.md)
- [Absolute spectral gap and l2 contraction factor of a reversible chain](../../../Probability/markov-chains/mixing-time-bounds/spectral-bounds-on-mixing-times/absolute-spectral-gap.md)

## Proof depends on

- [Szegedy quantum walk operator](szegedy-quantum-walk-operator.md)

## Sources

- M. Szegedy, *Quantum speed-up of Markov chain based algorithms*, Proc. 45th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2004), 32–41, Lemma 1 and Theorem 1. <https://doi.org/10.1109/FOCS.2004.53>
- F. Magniez, A. Nayak, J. Roland and M. Santha, *Search via quantum walk*, SIAM J. Comput. 40 (2011), 142–164, Theorem 3. <https://doi.org/10.1137/090745854>
