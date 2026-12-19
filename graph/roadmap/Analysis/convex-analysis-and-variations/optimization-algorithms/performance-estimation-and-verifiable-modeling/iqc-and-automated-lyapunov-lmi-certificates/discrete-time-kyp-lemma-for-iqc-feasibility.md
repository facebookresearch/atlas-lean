# Discrete-time Kalman–Yakubovich–Popov (KYP) lemma

For a controllable discrete-time linear system $(A, B)$ with no eigenvalues of $A$ on the unit circle and a symmetric weighting matrix $Q$, a strict frequency-domain Hermitian inequality on the unit circle $\{e^{i\omega} : \omega \in \mathbb{R}\}$ holds if and only if there exists a symmetric matrix $P$ satisfying the discrete-time dissipation LMI.

Let $A \in \mathbb{R}^{n \times n}$ have no eigenvalues on the unit circle $\mathbb{T} = \{z \in \mathbb{C} : |z| = 1\}$, let $B \in \mathbb{R}^{n \times m}$ be such that $(A, B)$ is controllable (or stabilizable), and let $Q = Q^\top \in \mathbb{R}^{(n+m) \times (n+m)}$ be symmetric. The following two statements are equivalent:

**Frequency-domain inequality (FDI):** For every $\omega \in [0, 2\pi]$,

$$
\begin{pmatrix} (e^{i\omega} I - A)^{-1} B \\ I_m \end{pmatrix}^* Q \begin{pmatrix} (e^{i\omega} I - A)^{-1} B \\ I_m \end{pmatrix} \prec 0.
$$

**Dissipation linear matrix inequality (LMI):** There exists a symmetric matrix $P = P^\top \in \mathbb{R}^{n \times n}$ such that

$$
\begin{pmatrix} A^\top P A - P & A^\top P B \\ B^\top P A & B^\top P B \end{pmatrix} + Q \prec 0.
$$

When $A$ is Schur stable ($\rho(A) < 1$), the non-strict version ($\preceq 0$) holds under controllability of $(A, B)$ (Rantzer 1996, Theorem 1). In IQC optimization analysis, the KYP lemma translates frequency-domain stability multipliers on the Lur'e loop into finite-dimensional convex LMIs solvable by semidefinite programming.

## Depends on

- [The bounded-real lemma](../../../../control-theory/optimal-robust-and-adaptive-control/robust-and-h-infinity-control/the-bounded-real-lemma.md)
- [Discrete-time dissipation inequality and an ℓ² gain certificate](../../../../control-theory/optimal-robust-and-adaptive-control/robust-and-h-infinity-control/discrete-time-dissipation-inequality-and-an-l2-gain-certificate.md)

## Proof depends on

- [The bounded-real lemma](../../../../control-theory/optimal-robust-and-adaptive-control/robust-and-h-infinity-control/the-bounded-real-lemma.md)
- [Weak duality and strong duality for conic programs](../../../optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)

## Sources

- A. Rantzer, "On the Kalman–Yakubovich–Popov lemma," *Systems & Control Letters* 28(1):7–10, 1996, Theorem 1 and Section 2, [doi:10.1016/0167-6911(95)00063-1](https://doi.org/10.1016/0167-6911(95)00063-1).
- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and Control Theory*, SIAM, 1994, Chapter 2, [doi:10.1137/1.9781611970777](https://doi.org/10.1137/1.9781611970777).
