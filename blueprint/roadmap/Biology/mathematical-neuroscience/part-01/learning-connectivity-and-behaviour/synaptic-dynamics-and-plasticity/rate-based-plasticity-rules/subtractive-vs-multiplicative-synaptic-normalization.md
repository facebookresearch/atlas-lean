# Subtractive versus multiplicative synaptic weight normalization

Under symmetric $n$-input Hebbian learning with positive cross-input correlation ($n \ge 2$), multiplicative normalization preserves the uniform equal-weight state whereas subtractive normalization exponentially amplifies any asymmetry orthogonal to the uniform vector.

**Theorem.** Let $n \ge 2$ and let $Q = a I_n + b \mathbf{1}\mathbf{1}^\top$ be a symmetric positive definite input correlation matrix with $a > 0$ and $b > 0$ (so the uniform vector $\mathbf{1}$ is the unique leading eigenvector with eigenvalue $a + n b$, while the orthogonal complement $\mathbf{1}^\perp$ has eigenvalue $a < a + n b$). Compare the two constrained Hebbian flows on the positive orthant with $\tau_w > 0$:

1. *Multiplicative normalization* (Oja flow $\tau_w \dot{w} = Q w - (w^\top Q w) w$): every solution with $\mathbf{1}^\top w(0) > 0$ converges to the uniform unit vector $n^{-1/2}\mathbf{1}$, so all inputs retain equal synaptic weight and no input selectivity develops.
2. *Subtractive normalization* on the invariant hyperplane $\{w \in \mathbb{R}^n : \mathbf{1}^\top w = S\}$ ($S > 0$):

    $$
    \tau_w \dot{w} = Q w - \frac{\mathbf{1}^\top Q w}{n}\,\mathbf{1} = a\Bigl(w - \frac{S}{n}\mathbf{1}\Bigr),
    $$

    for which the hyperplane $\mathbf{1}^\top w = S$ is invariant and every perturbation $\delta w \in \mathbf{1}^\perp \setminus \{0\}$ around the uniform equilibrium $(S/n)\mathbf{1}$ grows exponentially at rate $a / \tau_w > 0$.

**Derivation.** For multiplicative normalization, $Q$ has simple top eigenvalue $a + n b > a$ with unit eigenvector $n^{-1/2}\mathbf{1}$, so Oja convergence forces $w(t) \to n^{-1/2}\mathbf{1}$. For subtractive normalization, projecting $Q w$ onto $\mathbf{1}^\perp$ annihilates the $b\mathbf{1}\mathbf{1}^\top w$ component completely, leaving $\tau_w \dot{w}_\perp = a w_\perp$ with $a > 0$; thus any initial asymmetry amplifies exponentially, producing winner-take-all or ocular-dominance segregation under box constraints.

## Depends on

- [Linear Hebbian correlation plasticity and unbounded norm growth](hebbian-correlation-plasticity-and-unbounded-growth.md)
- [Oja Field](../../../../convergence-of-oja-s-principal-component-rule/oja-field.md)

## Proof depends on

- [Linear Hebbian correlation plasticity and unbounded norm growth](hebbian-correlation-plasticity-and-unbounded-growth.md)
- [Oja Field](../../../../convergence-of-oja-s-principal-component-rule/oja-field.md)
- [Convergence of the averaged Oja rule](../../../../convergence-of-oja-s-principal-component-rule/tendsto-oja.md)

## Sources

- K. D. Miller and D. J. C. MacKay, "The role of constraints in Hebbian learning," *Neural Computation* 6(1) (1994), 100–126. <https://doi.org/10.1162/neco.1994.6.1.100>
- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 8, §8.2. <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
