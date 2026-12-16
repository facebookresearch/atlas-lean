# Linear Hebbian correlation plasticity and unbounded norm growth

Under the unnormalized linear Hebbian rate rule driven by a positive semidefinite input correlation matrix, the synaptic weight norm diverges exponentially whenever the initial weight has a nonzero component in a positive eigenspace, and, when the leading eigenvalue is simple and the initial weight has a nonzero leading component, the normalized weight converges to the signed leading eigenvector.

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

## Remarks

The source's claims beyond the statement above. Gerstner, Kistler, Naud and Paninski, *Neuronal Dynamics*, §19.3.2: "while the direction of the weight vector moves in the direction of the principal component, the norm of the weight vector grows without bounds. However, variants of Hebbian learning such as the Oja learning rule (19.7) allow us to normalize the length of the weight vector without changing its direction".

## Sources

- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 8, §8.2, Eqs. (8.5)–(8.11). <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
- W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Ch. 19, §19.3.2. <https://doi.org/10.1017/CBO9781107447615>
