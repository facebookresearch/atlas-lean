# Subtractive versus multiplicative synaptic weight normalization

For $n \ge 2$ inputs with correlation matrix $Q = a I_n + b \mathbf{1}\mathbf{1}^\top$ ($a, b > 0$) and time constant $\tau_w > 0$, multiplicative (Oja) normalization has the uniform unit vector $n^{-1/2}\mathbf{1}$ as an equilibrium and drives every solution with $\mathbf{1}^\top w(0) > 0$ to it, whereas subtractive normalization on the hyperplane $\mathbf{1}^\top w = S$ ($S > 0$) amplifies every nonzero deviation from the uniform equilibrium $(S/n)\mathbf{1}$ exponentially, at rate $a/\tau_w$.

**Theorem.** Let $n \ge 2$ and let $Q = a I_n + b \mathbf{1}\mathbf{1}^\top$ be a symmetric positive definite input correlation matrix with $a > 0$ and $b > 0$ (so the uniform vector $\mathbf{1}$ is the unique leading eigenvector with eigenvalue $a + n b$, while the orthogonal complement $\mathbf{1}^\perp$ has eigenvalue $a < a + n b$). Compare the two constrained Hebbian flows on $\mathbb{R}^n$ with $\tau_w > 0$:

1. *Multiplicative normalization* (Oja flow $\tau_w \dot{w} = Q w - (w^\top Q w) w$): every solution with $\mathbf{1}^\top w(0) > 0$ converges to the uniform unit vector $n^{-1/2}\mathbf{1}$, so in the limit all inputs have equal synaptic weight.
2. *Subtractive normalization* on the invariant hyperplane $\{w \in \mathbb{R}^n : \mathbf{1}^\top w = S\}$ ($S > 0$):

    $$
    \tau_w \dot{w} = Q w - \frac{\mathbf{1}^\top Q w}{n}\,\mathbf{1} = a\Bigl(w - \frac{S}{n}\mathbf{1}\Bigr),
    $$

    for which the hyperplane $\mathbf{1}^\top w = S$ is invariant and every perturbation $\delta w \in \mathbf{1}^\perp \setminus \{0\}$ around the uniform equilibrium $(S/n)\mathbf{1}$ grows exponentially at rate $a / \tau_w > 0$.

**Derivation.** For multiplicative normalization, $Q$ has simple top eigenvalue $a + n b > a$ with unit eigenvector $n^{-1/2}\mathbf{1}$, so Oja convergence forces $w(t) \to n^{-1/2}\mathbf{1}$. For subtractive normalization, projecting $Q w$ onto $\mathbf{1}^\perp$ annihilates the $b\mathbf{1}\mathbf{1}^\top w$ component completely, leaving $\tau_w \dot{w}_\perp = a w_\perp$ with $a > 0$; thus any initial asymmetry amplifies exponentially.

## Expansion

Statement prerequisites:

- [Oja Field](../../../../convergence-of-oja-s-principal-component-rule/oja-field.md)

Proof prerequisites:

- [Oja Field](../../../../convergence-of-oja-s-principal-component-rule/oja-field.md)
- [Convergence of the averaged Oja rule](../../../../convergence-of-oja-s-principal-component-rule/tendsto-oja.md)

## Sources

- K. D. Miller and D. J. C. MacKay, "The role of constraints in Hebbian learning," *Neural Computation* 6(1) (1994), 100–126. <https://doi.org/10.1162/neco.1994.6.1.100>
- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 8, §8.2. <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
