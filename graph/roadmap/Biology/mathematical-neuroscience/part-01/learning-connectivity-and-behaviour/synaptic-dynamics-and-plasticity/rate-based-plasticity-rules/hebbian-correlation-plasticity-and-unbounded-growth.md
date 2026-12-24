# Linear Hebbian correlation plasticity and unbounded norm growth

Under the unnormalized linear Hebbian rate rule driven by a positive semidefinite input correlation matrix, the synaptic weight norm diverges exponentially whenever the initial weight has a nonzero component in a positive eigenspace, and, when $\lambda_1 > \lambda_k$ for every $k \ne 1$ and $e_1^\top w_0 \ne 0$, the normalized weight converges to $\operatorname{sgn}(e_1^\top w_0)\, e_1$.

**Theorem.** Let $Q \in \mathbb{R}^{n \times n}$ ($n \ge 1$) be a real matrix with real eigenvalues $\lambda_1, \dots, \lambda_n$ and an orthonormal eigenbasis $e_1, \dots, e_n$ (no positive-semidefiniteness, ordering, or nonnegativity assumptions on $\lambda_k$ are needed). Let $\tau_w > 0$, and consider the averaged linear Hebbian ODE for the postsynaptic response $v = w^\top u$:

$$
\tau_w \frac{dw}{dt} = \mathbb{E}[v\, u] = Q w, \qquad w(0) = w_0 \in \mathbb{R}^n.
$$

1. The unique global solution on $[0, \infty)$ is

    $$
    w(t) = e^{(t/\tau_w) Q} w_0 = \sum_{k=1}^n (e_k^\top w_0)\, e^{\lambda_k t / \tau_w}\, e_k.
    $$

2. Whenever $w_0$ has a nonzero projection onto any eigenspace with $\lambda_k > 0$, the Euclidean norm diverges exponentially: $\|w(t)\|_2 \to \infty$ as $t \to \infty$.

3. If $\lambda_1 > \lambda_k$ for every $k \ne 1$ and $e_1^\top w_0 \ne 0$, then the normalized weight vector converges to the signed eigenvector at index $1$:

    $$
    \lim_{t \to \infty} \frac{w(t)}{\|w(t)\|_2} = \operatorname{sgn}(e_1^\top w_0)\, e_1.
    $$

## Remarks

The source's claims beyond the statement above. Gerstner, Kistler, Naud and Paninski, *Neuronal Dynamics*, §19.3.2: the weight vector turns towards the principal component while its norm increases without limit; Hebbian-learning variants such as Oja's rule (19.7) normalize the weight vector's length and leave its direction unchanged.

Dayan–Abbott and Gerstner et al. assume a positive semidefinite correlation matrix and eigenvalue ordering; the more general statement without those assumptions is derived here.

## Sources

- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 8, §8.2, Eqs. (8.5)–(8.11). <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
- W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Ch. 19, §19.3.2. <https://doi.org/10.1017/CBO9781107447615>
