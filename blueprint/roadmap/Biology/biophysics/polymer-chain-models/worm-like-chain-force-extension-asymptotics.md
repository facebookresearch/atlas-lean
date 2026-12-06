# Small-force and large-force elasticity of the worm-like chain

In the long-chain limit $L_c / L_p \to \infty$, the three-dimensional inextensible worm-like chain obeys linear entropic elasticity $\langle z \rangle / L_c \sim \frac{2 L_p f}{3 k_B T}$ at small force and an inverse-square-root approach to full extension $1 - \langle z \rangle / L_c \sim \frac{1}{2} \sqrt{k_B T / (L_p f)}$ at large force.

**Setting.** Consider the three-dimensional stretched worm-like chain with contour length $L_c > 0$, persistence length $L_p = \kappa / (k_B T) > 0$, force $f > 0$ along $\hat{\mathbf{z}}$, and dimensionless force $\tilde{f} = f L_p / (k_B T) > 0$. Define the thermodynamic mean relative extension

$$u(\tilde{f}) = \lim_{L_c \to \infty} L_c^{-1} \langle \mathbf{r}(L_c) \cdot \hat{\mathbf{z}} - \mathbf{r}(0) \cdot \hat{\mathbf{z}} \rangle,$$

and let $\lambda_0(\tilde{f})$ be the principal eigenvalue of the Schrödinger operator $L_{\tilde{f}} = -\frac{1}{2} \Delta_{S^2} - \tilde{f} \cos\theta$ on $L^2(S^2)$.

**Theorem (Marko–Siggia elasticity asymptotics).** For every $\tilde{f} > 0$, the long-chain extension satisfies $u(\tilde{f}) = -\lambda_0'(\tilde{f})$, with asymptotic regimes:

1. **Low-force regime ($\tilde{f} \to 0^+$):**

$$u(\tilde{f}) \sim \frac{2}{3} \tilde{f}, \qquad \text{i.e.} \quad \frac{\langle z \rangle}{L_c} \sim \frac{2 L_p f}{3 k_B T}.$$

2. **High-force regime ($\tilde{f} \to \infty$):**

$$1 - u(\tilde{f}) \sim \frac{1}{2\sqrt{\tilde{f}}}, \qquad \text{i.e.} \quad \frac{f L_p}{k_B T} \sim \frac{1}{4(1 - \langle z \rangle / L_c)^2}.$$

In contrast to the freely jointed chain's $O(\tilde{f}^{-1})$ high-force deficit, continuous bending fluctuations produce the slower $O(\tilde{f}^{-1/2})$ saturation law.

## Depends on

- [Bending Hamiltonian and persistence length of the worm-like chain](worm-like-chain-bending-hamiltonian-and-persistence-length.md)
- [Mean-square end-to-end distance of the worm-like chain](worm-like-chain-mean-square-end-to-end-distance-kratky-porod.md)

## Proof depends on

- [Bending Hamiltonian and persistence length of the worm-like chain](worm-like-chain-bending-hamiltonian-and-persistence-length.md)
- [Mean-square end-to-end distance of the worm-like chain](worm-like-chain-mean-square-end-to-end-distance-kratky-porod.md)

## Expansion

Decompose into four self-contained sub-results:

1. Transfer-operator correspondence relating the path-integral free energy per unit length of the worm-like chain to the principal eigenvalue $\lambda_0(\tilde{f})$ of $-\frac{1}{2}\Delta_{S^2} - \tilde{f}\cos\theta$ on $S^2$.
2. Hellmann–Feynman differentiation $u(\tilde{f}) = -\lambda_0'(\tilde{f})$ (equalling $\langle \cos\theta \rangle_{\psi_0}$) and analyticity of the simple ground-state eigenvalue for $\tilde{f} \ge 0$.
3. Second-order Rayleigh–Schrödinger perturbation expansion around $\tilde{f} = 0$ on spherical harmonics $Y_{0,0}, Y_{1,0}$, giving $\lambda_0(\tilde{f}) = -\frac{1}{3}\tilde{f}^2 + O(\tilde{f}^4)$ and $u(\tilde{f}) = \frac{2}{3}\tilde{f} + O(\tilde{f}^3)$.
4. High-force semiclassical harmonic-oscillator expansion around $\theta = 0$ in two transverse angular modes, yielding

$$\lambda_0(\tilde{f}) = -\tilde{f} + \sqrt{\tilde{f}} + c_0 + O(\tilde{f}^{-1/2}), \qquad 1 - \langle \cos\theta \rangle_{\psi_0} = \frac{1}{2\sqrt{\tilde{f}}} + O(\tilde{f}^{-1}).$$

Derived here, not stated in the source: the remainder orders $u(\tilde{f}) = \frac{2}{3}\tilde{f} + O(\tilde{f}^3)$ and $1 - u(\tilde{f}) = \frac{1}{2\sqrt{\tilde{f}}} + O(\tilde{f}^{-1})$ in items 3 and 4, which use the parity and analyticity of the ground-state eigenvalue and the next semiclassical order.

## Sources

- J. F. Marko and E. D. Siggia, "Stretching DNA", *Macromolecules* 28(26) (1995), 8759–8770, Sec. II–III, Eqs. (4)–(10), in particular Eq. (5) and the limits after Eq. (14). <https://doi.org/10.1021/ma00130a008>
