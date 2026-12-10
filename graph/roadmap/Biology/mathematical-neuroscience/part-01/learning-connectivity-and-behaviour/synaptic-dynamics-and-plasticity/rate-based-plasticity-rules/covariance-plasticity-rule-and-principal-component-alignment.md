# Covariance plasticity rule and principal-component alignment

Replacing raw pre- and postsynaptic rates in Hebbian learning by mean-centered fluctuations replaces the input second-moment matrix with the covariance matrix, and under Oja normalization drives synaptic weights to the top principal component.

**Theorem.** Let $u$ be a square-integrable $\mathbb{R}^n$-valued random input vector with mean $\bar{u} = \mathbb{E}[u]$ and symmetric positive semidefinite covariance matrix

$$
C = \operatorname{Cov}(u) = \mathbb{E}\bigl[(u - \bar{u})(u - \bar{u})^\top\bigr] \succeq 0.
$$

For a linear neuron $v = w^\top u$ with mean activity $\bar{v} = \mathbb{E}[v] = w^\top \bar{u}$, the averaged Sejnowski *covariance plasticity rule* satisfies

$$
\mathbb{E}\bigl[(v - \bar{v})(u - \bar{u})\bigr] = \mathbb{E}\bigl[(v - \bar{v})u\bigr] = C w.
$$

Consequently, the Oja-normalized covariance dynamics ($\tau_w > 0$)

$$
\tau_w \frac{dw}{dt} = C w - (w^\top C w) w
$$

has the exact form of the averaged Oja flow for $C$. If $C$ has a simple strictly positive top eigenvalue $\lambda_1 > 0$ with unit eigenvector $c_1$, then every trajectory with $w(0)^\top c_1 > 0$ converges to $c_1$ (and every trajectory with $w(0)^\top c_1 < 0$ converges to $-c_1$), decaying exponentially fast near $\pm c_1$.

## Sources

- T. J. Sejnowski, "Storing covariance with nonlinearly interacting neurons," *Journal of Mathematical Biology* 4(4) (1977), 303–321. <https://doi.org/10.1007/BF00275079>
- E. Oja, "A simplified neuron model as a principal component analyzer," *Journal of Mathematical Biology* 15(3) (1982), 267–273. <https://doi.org/10.1007/BF00275687>
- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 8, §8.2. <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
