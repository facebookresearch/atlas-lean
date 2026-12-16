# Non-resonant homological equations at an equilibrium

When the stable eigenvalues of an equilibrium are non-resonant, the invariance equation determines the Taylor coefficients of the parameterization of the stable manifold uniquely from the equilibrium and the chosen eigenvectors, by solving one linear system for each multi-index.

Let $n \ge 1$, let $g$ be holomorphic on a neighbourhood of a point $p \in \mathbb{C}^n$ with $g(p) = 0$, and let $\lambda_1, \dots, \lambda_d$ ($d \ge 1$) be all the eigenvalues of $Dg(p)$ with negative real part, listed with their algebraic multiplicities. Assume they are **non-resonant**: for every $i = 1, \dots, d$,

$$k \cdot \lambda = k_1 \lambda_1 + \dots + k_d \lambda_d \ne \lambda_i \qquad \text{for all } k = (k_1, \dots, k_d) \in \mathbb{N}^d \text{ with } k \ne e_i,$$

where $e_i$ is the $i$-th unit vector and $\mathbb{N} = \{0, 1, 2, \dots\}$; in particular the $\lambda_i$ are distinct. Choose eigenvectors $\xi_i \ne 0$ with $Dg(p)\xi_i = \lambda_i \xi_i$. Write $|k| = k_1 + \dots + k_d$ and $\theta^k = \theta_1^{k_1} \cdots \theta_d^{k_d}$, and let $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_d)$.

For a formal power series $P(\theta) = \sum_{k \in \mathbb{N}^d} a_k \theta^k$ with $a_k \in \mathbb{C}^n$ and $a_0 = p$, let $c_k = c_k(a)$ denote the coefficients of the formal composition $g(P(\theta)) = \sum_k c_k \theta^k$; $c_0 = g(a_0) = g(p) = 0$, and $c_k$ depends only on the $a_{\hat k}$ with $\hat k_i \le k_i$ for all $i$. For $|k| \ge 1$ the coefficient $a_k$ enters $c_k$ only through the linear term, which gives the splitting $c_k = Dg(p)\, a_k + b_k$, where $b_k$ depends only on the $a_{\hat k}$ with $\hat k_i \le k_i$ for all $i$ and $\hat k \ne k$; in particular $b_k = 0$ for $|k| = 1$. The coefficient of $\theta^k$ in $DP(\theta)\Lambda\theta$ is $(k \cdot \lambda)\, a_k$.

Then there is exactly one formal power series $P$ with

$$a_0 = p, \qquad a_{e_i} = \xi_i \quad (i = 1, \dots, d),$$

that solves the invariance equation $DP(\theta)\Lambda\theta = g(P(\theta))$ as an identity of formal power series. Its coefficients are determined recursively in $|k|$: the equations for $|k| = 0$ and $|k| = 1$ hold by $g(p) = 0$ and the eigenvector equations, and for $|k| \ge 2$ the coefficient $a_k$ is the unique solution of the linear system

$$\big((k \cdot \lambda)\, I_n - Dg(p)\big)\, a_k = b_k ,$$

whose matrix is invertible because $\operatorname{Re}(k \cdot \lambda) < 0$ and $k \cdot \lambda$ differs from every $\lambda_i$. The statement asserts nothing about convergence of the series: the decay of the $a_k$ is not guaranteed a priori.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. B. van den Berg, J. D. Mireles James and C. Reinhardt, *Computing (un)stable manifolds with validated error bounds: non-resonant and resonant spectra*, J. Nonlinear Sci. 26(4) (2016), 1055–1095, §2.1, the non-resonance condition (4), the series (7), the invariance equation (8) and the constraints (9), and §2.2, the homological equations (16)–(19) and the paragraph after (16) stating that the recursion gives an a priori unique solution without guaranteed decay; section and equation numbers as in the authors' manuscript dated 2 June 2015. The sign of the linear system above follows from the coefficient equations (18) and the splitting (19), rather than from the printed form of (16).
