# Linear Hebbian correlation plasticity and unbounded norm growth

Under the unnormalized linear Hebbian rate rule driven by a positive semidefinite input correlation matrix, the synaptic weight norm diverges exponentially along positive eigenspaces while the normalized direction aligns with the leading eigenvector.

**Theorem.** Let $Q \in \mathbb{R}^{n \times n}$ ($n \ge 1$) be a real symmetric positive semidefinite input correlation matrix $Q = \mathbb{E}[u u^\top] \succeq 0$ with eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n \ge 0$ and orthonormal eigenvectors $e_1, \dots, e_n$. Let $\tau_w > 0$, and consider the averaged linear Hebbian ODE for the postsynaptic response $v = w^\top u$:

$$
\tau_w \frac{dw}{dt} = \mathbb{E}[v\, u] = Q w, \qquad w(0) = w_0 \in \mathbb{R}^n.
$$

1. The unique global solution on $[0, \infty)$ is

    $$
    w(t) = e^{(t/\tau_w) Q} w_0 = \sum_{k=1}^n (e_k^\top w_0)\, e^{\lambda_k t / \tau_w}\, e_k.
    $$

2. Whenever $w_0$ has a nonzero projection onto any eigenspace with $\lambda_k > 0$, the Euclidean norm diverges exponentially: $\|w(t)\|_2 \to \infty$ as $t \to \infty$.

3. If the top eigenvalue is simple ($\lambda_1 > \lambda_2$) and $e_1^\top w_0 \ne 0$, then the normalized weight vector converges to the signed principal eigenvector:

    $$
    \lim_{t \to \infty} \frac{w(t)}{\|w(t)\|_2} = \operatorname{sgn}(e_1^\top w_0)\, e_1.
    $$

**Derivation.** Diagonalizing $Q$ in the orthonormal eigenbasis decouples the linear ODE into scalar equations $\tau_w \dot{c}_k = \lambda_k c_k$ with $c_k(t) = c_k(0)e^{\lambda_k t / \tau_w}$. Factoring out $|c_1(0)|e^{\lambda_1 t / \tau_w}$ shows that every subleading component decays relative to $c_1(t)$ as $e^{-(\lambda_1 - \lambda_k)t/\tau_w} \to 0$. Unbounded growth motivates multiplicative stabilization such as Oja's rule or sliding-threshold rules.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 8, §8.2, Eqs. (8.5)–(8.11). <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
- W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Ch. 19, §19.3.2. <https://doi.org/10.1017/CBO9781107447615>
