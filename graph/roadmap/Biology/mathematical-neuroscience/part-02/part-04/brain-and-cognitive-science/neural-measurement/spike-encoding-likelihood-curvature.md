# Curvature of a log-linear spike-count likelihood

In a log-linear neural encoding model, stimulus features predict the logarithm of a neuron's firing rate. The log-likelihood is concave even when the features are redundant, but concavity does not guarantee a finite maximum.

For finitely many bins, fix feature vectors $x_i\in\mathbb R^d$, durations $\Delta_i>0$ and counts $n_i\in\mathbb N$ (zero allowed). Use the [Poisson spike-count model](poisson-spike-count-encoding.md) with expected counts $m_i(\beta)=\Delta_i\exp(x_i^{\mathsf T}\beta)$. Up to a constant independent of $\beta$, its log-likelihood and Hessian are

$$
\ell(\beta)=\sum_i\{n_i x_i^{\mathsf T}\beta-m_i(\beta)\},\qquad
\nabla^2\ell(\beta)=-\sum_i m_i(\beta)x_ix_i^{\mathsf T}.
$$

**Derivation.** Each gradient term is $(n_i-m_i)x_i$. For every direction $v$, the second derivative along $v$ is $-\sum_i m_i(x_i^{\mathsf T}v)^2\leq 0$. It is strictly negative for every nonzero direction if the feature vectors span $\mathbb R^d$. A direction orthogonal to every feature leaves every predicted firing rate unchanged.

**Boundary case.** With intercept as the sole feature ($x_i=1$), at least one bin and all counts zero, the log-likelihood increases toward its supremum as the intercept tends to $-\infty$. Even full rank is not enough for a finite maximum.

## Expansion

Statement prerequisites:

- [Poisson spike-count encoding model](poisson-spike-count-encoding.md)

Proof prerequisites:

- [Poisson spike-count encoding model](poisson-spike-count-encoding.md)

## Sources

- W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge University Press, 2014), [§10.2.1, Eqs. (10.21)–(10.24) and the concavity criterion](https://neuronaldynamics.epfl.ch/online/Ch10.S2.html). The Hessian and intercept example specialize the displayed likelihood to the exponential nonlinearity.
