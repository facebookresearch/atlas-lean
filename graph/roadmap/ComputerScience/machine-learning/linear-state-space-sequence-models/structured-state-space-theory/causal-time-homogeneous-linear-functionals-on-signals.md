# Continuous linear, causal, regular and time-homogeneous functionals on signals

Fix $d \ge 1$. The input space is $\mathcal X = C_0(\mathbb R, \mathbb R^d)$, the continuous functions $x : \mathbb R \to \mathbb R^d$, $t \mapsto x_t$, that vanish at infinity, with the norm $\|x\|_{\mathcal X} = \sup_{t \in \mathbb R} \|x_t\|_\infty$, where $\|\cdot\|_\infty$ is the maximum of the absolute values of the $d$ coordinates. Consider a family $\{H_t : t \in \mathbb R\}$ of functionals $H_t : \mathcal X \to \mathbb R$.

- **Causal.** $H_t$ is causal if $H_t(x) = H_t(x')$ for every pair $x, x' \in \mathcal X$ with $x_s = x'_s$ for all $s \le t$.
- **Continuous linear.** A functional $H : \mathcal X \to \mathbb R$ is continuous linear if $H(\lambda x + \lambda' x') = \lambda H(x) + \lambda' H(x')$ for all $x, x' \in \mathcal X$ and $\lambda, \lambda' \in \mathbb R$, and $\sup_{\|x\|_{\mathcal X} \le 1} H(x) < \infty$; its norm is $\|H\| = \sup_{\|x\|_{\mathcal X} \le 1} |H(x)|$.
- **Regular.** A functional $H : \mathcal X \to \mathbb R$ is regular if $H(x^{(n)}) \to 0$ for every sequence $(x^{(n)})_{n \ge 1}$ in $\mathcal X$ with $\sup_n \|x^{(n)}\|_{\mathcal X} \le 1$ and $x^{(n)}_t \to 0$ for Lebesgue-almost every $t \in \mathbb R$.
- **Time-homogeneous.** The family $\{H_t\}$ is time-homogeneous if $H_t(x) = H_{t+\tau}(x^{(\tau)})$ for all $t, \tau \in \mathbb R$ and $x \in \mathcal X$, where $x^{(\tau)}_s = x_{s-\tau}$ is $x$ shifted to the right by $\tau$.

The family $\{H_t\}$ is causal, continuous linear or regular when each $H_t$ is.

## Depends on

None.

## Proof depends on

None.

## Sources

- Z. Li, J. Han, W. E and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, <https://jmlr.org/papers/v23/21-0368.html>: §3.1, the input space (3) and its norm (4), p. 6; Definitions 2, 3, 4 and 5, pp. 7–8.
