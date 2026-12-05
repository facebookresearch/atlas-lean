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

**Derivation.** Because $v - \bar{v} = w^\top(u - \bar{u})$ has zero mean, $\mathbb{E}[(v - \bar{v})\bar{u}] = 0$, so subtracting the mean from either $v$ alone or both $v$ and $u$ yields the identical drift $C w$. Rescaling time by $\tilde{t} = t / \tau_w$ reduces the normalized flow directly to the averaged Oja equation on the positive semidefinite matrix $C$, to which the Oja convergence and exponential-stability theorems apply verbatim.

## Depends on

- [Linear Hebbian correlation plasticity and unbounded norm growth](hebbian-correlation-plasticity-and-unbounded-growth.md)
- [Oja Field](../../../../convergence-of-oja-s-principal-component-rule/oja-field.md)

## Proof depends on

- [Linear Hebbian correlation plasticity and unbounded norm growth](hebbian-correlation-plasticity-and-unbounded-growth.md)
- [Oja Field](../../../../convergence-of-oja-s-principal-component-rule/oja-field.md)
- [Convergence of the averaged Oja rule](../../../../convergence-of-oja-s-principal-component-rule/tendsto-oja.md)
- [Exponential stability of the principal eigenvector](../../../../convergence-of-oja-s-principal-component-rule/exponentially-stable-oja.md)

## Sources

- T. J. Sejnowski, "Storing covariance with nonlinearly interacting neurons," *Journal of Mathematical Biology* 4(4) (1977), 303–321. <https://doi.org/10.1007/BF00275079>
- E. Oja, "A simplified neuron model as a principal component analyzer," *Journal of Mathematical Biology* 15(3) (1982), 267–273. <https://doi.org/10.1007/BF00275687>
- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 8, §8.2. <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
