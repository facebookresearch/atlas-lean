# Lévy–Khintchin formula for a Lévy process

Let $X$ be a [Lévy process](levy-process.md). The law of $X_1$ is infinitely divisible; let $\kappa$ be its characteristic exponent from the [Lévy–Khintchin representation](../levy-khintchin.md), so that $\mathbb E[e^{i\theta X_1}] = e^{\kappa(\theta)}$ with $\kappa$ continuous and $\kappa(0) = 0$. Then for all $t \ge 0$ and $\theta \in \mathbb R$,

$$\mathbb E\bigl[e^{i\theta X_t}\bigr] = e^{t\kappa(\theta)}.$$

## Expansion

Statement prerequisites:

- [Lévy process](levy-process.md): $X$.
- [Lévy–Khintchin representation on the real line](../levy-khintchin.md): $\kappa$.

Proof prerequisites:

Let $\varphi_t(\theta) = \mathbb E[e^{i\theta X_t}]$. Stationary independent increments give $\varphi_{s + t} = \varphi_s \varphi_t$. For $n \ge 1$, $\varphi_{1/n}^n = e^{\kappa}$ and $\varphi_{1/n}$ is continuous, nonvanishing and equal to $1$ at $\theta = 0$, so $\varphi_{1/n} = e^{\kappa/n}$; hence $\varphi_t = e^{t\kappa}$ for rational $t \ge 0$. For general $t$, take rationals $t_k \downarrow t$: right continuity of the paths and bounded convergence give $\varphi_{t_k}(\theta) \to \varphi_t(\theta)$.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 1.1, the definition of the characteristic exponent, $E(e^{i\theta X_t}) = e^{-t\Psi(\theta)}$, and the Lévy–Khintchine formula (1.1).
