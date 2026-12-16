# Polynomial normal form for a regular resonance at an equilibrium

When the stable eigenvalues of an equilibrium have exactly one resonance $\tilde k \cdot \lambda = \lambda_{\tilde\imath}$, replacing the linear model flow by the polynomial normal form $h(\theta) = \Lambda\theta + \tau\theta^{\tilde k}e_{\tilde\imath}$ restores unique solvability of the homological equations, with the coefficient $\tau$ determined by a bordered linear system.

Let $n \ge 1$, let $p \in \mathbb{R}^n$, and let $g$ be holomorphic on a neighbourhood of $p$ in $\mathbb{C}^n$ and real, $g(\bar u) = \overline{g(u)}$ (a real analytic vector field extended to $\mathbb{C}^n$), with $g(p) = 0$. Let $\lambda_1, \dots, \lambda_d$ ($d \ge 1$) be all the eigenvalues of $Dg(p)$ with negative real part, listed with their algebraic multiplicities and ordered as in [Real charts from conjugation-symmetric Taylor coefficients](real-charts-from-conjugation-symmetric-coefficients.md): $s$ complex-conjugate pairs first, so that $\lambda^* = \lambda$, then the real ones. Choose eigenvectors $\xi_i \ne 0$, $Dg(p)\xi_i = \lambda_i\xi_i$, with $\xi^* = \xi$. Use the multi-index notation $k \cdot \lambda$, $|k|$, $\theta^k$, $e_i$ and the formal coefficients $c_k$ of $g(P(\theta))$ of [Non-resonant homological equations at an equilibrium](non-resonant-homological-equations-at-an-equilibrium.md), and for $|k| \ge 1$ write $b_k = c_k - Dg(p)\,a_k$, which depends only on the $a_{\hat k}$ with $\hat k \le k$ componentwise and $\hat k \ne k$. Assume a **single regular resonance**: there are $\tilde\imath \in \{2s + 1, \dots, d\}$, so that $\lambda_{\tilde\imath}$ is real, and $\tilde k \in \mathbb{N}^d$ with $|\tilde k| \ge 2$, invariant under the involution, $\tilde k^* = \tilde k$, and

$$\tilde k \cdot \lambda = \lambda_{\tilde\imath},$$

and $k \cdot \lambda \ne \lambda_i$ for every other pair $(k, i)$ with $k \in \mathbb{N}^d$, $k \ne e_i$. Then $\tilde k_{\tilde\imath} = 0$, the $\lambda_i$ are distinct, $\lambda_{\tilde\imath}$ is an algebraically simple eigenvalue of the real matrix $Dg(p)$, and $\xi_{\tilde\imath} \in \mathbb{R}^n$. Fix $\zeta \in \mathbb{R}^n \setminus \{0\}$ with $(Dg(p) - \lambda_{\tilde\imath} I_n)^{\mathsf T}\zeta = 0$.

For $\tau \in \mathbb{C}$ and $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_d)$ put $h_\tau(\theta) = \Lambda\theta + \tau\,\theta^{\tilde k} e_{\tilde\imath}$. For a formal series $P(\theta) = \sum_k a_k\theta^k$, the coefficient of $\theta^k$ in $DP(\theta)\,h_\tau(\theta)$ is $(k \cdot \lambda)\,a_k + \tau(k_{\tilde\imath} + 1)\,a_{k + e_{\tilde\imath} - \tilde k}$ when $k \ge \tilde k$ componentwise, and $(k \cdot \lambda)\,a_k$ otherwise.

Then there are exactly one $\tau \in \mathbb{C}$ and one formal series $P$ with $a_0 = p$ and $a_{e_i} = \xi_i$ for $i = 1, \dots, d$, solving $DP(\theta)\,h_\tau(\theta) = g(P(\theta))$ as an identity of formal power series and satisfying the normalization $\zeta^{\mathsf T} a_{\tilde k} = 0$.

**Recursion.** The coefficients are found recursively in $|k|$. For $|k| \ge 2$ and $k \ne \tilde k$, $a_k$ solves $((k \cdot \lambda) I_n - Dg(p))\,a_k = b_k$ when $k \not\ge \tilde k$, and the same system with right-hand side $b_k - \tau(k_{\tilde\imath} + 1)\,a_{k + e_{\tilde\imath} - \tilde k}$ when $k \ge \tilde k$, where $|k + e_{\tilde\imath} - \tilde k| < |k|$; each of these matrices is invertible. At $k = \tilde k$ the pair $(\tau, a_{\tilde k})$ is the unique solution of

$$\begin{pmatrix} \xi_{\tilde\imath} & \lambda_{\tilde\imath} I_n - Dg(p) \\ 0 & \zeta^{\mathsf T} \end{pmatrix} \begin{pmatrix} \tau \\ a_{\tilde k} \end{pmatrix} = \begin{pmatrix} b_{\tilde k} \\ 0 \end{pmatrix},$$

whose $(n+1) \times (n+1)$ matrix is invertible, with $\zeta^{\mathsf T}\xi_{\tilde\imath} \ne 0$; in particular

$$\tau = \frac{\zeta^{\mathsf T} b_{\tilde k}}{\zeta^{\mathsf T}\xi_{\tilde\imath}},$$

which does not depend on the choice of $\zeta$.

**Reality.** If moreover all $\lambda_i$ are real ($s = 0$), so that all $\xi_i$ are real, then $\tau$ and all $a_k$ are real.

**Model flow.** The solution of $\dot\theta = h_\tau(\theta)$ with $\theta(0) = \theta$ is $\theta_i(t) = e^{\lambda_i t}\theta_i$ for $i \ne \tilde\imath$ and $\theta_{\tilde\imath}(t) = e^{\lambda_{\tilde\imath} t}(\theta_{\tilde\imath} + \tau\theta^{\tilde k} t)$, so every solution tends to $0$ as $t \to \infty$.

## Depends on

- [Non-resonant homological equations at an equilibrium](non-resonant-homological-equations-at-an-equilibrium.md): the multi-index notation and the formal coefficients $c_k$.
- [Real charts from conjugation-symmetric Taylor coefficients](real-charts-from-conjugation-symmetric-coefficients.md): the ordering $\lambda^* = \lambda$ and the involutions on eigenvectors and multi-indices.

## Proof depends on

None.

## Sources

- J. B. van den Berg, J. D. Mireles James and C. Reinhardt, *Computing (un)stable manifolds with validated error bounds: non-resonant and resonant spectra*, J. Nonlinear Sci. 26(4) (2016), 1055–1095, §2.4, the resonance (25), the normal form (26), the coefficient equations (27), the bordered system and Lemma 2.4 (which the source attributes to a standard reference), the normalization (29) and the formula (30) for $\tau$ with the paragraph after it on reality and independence of $\zeta$, and §2.5, Proof 2.6, for the explicit flow of the normal form; section, lemma and equation numbers as in the authors' manuscript dated 2 June 2015. The hypotheses that $g$ is real, $\lambda_{\tilde\imath}$ is real and $\tilde k^* = \tilde k$ are those of the source's codimension-one setting, and Lemma 2.4 is stated there for real matrices. The sign of the bordered system above follows from the coefficient equations (27) with the splitting $c_k = Dg(p)\,a_k + b_k$, rather than from the printed form of (28).
