# Properties and asymptotic matching of the Marko–Siggia interpolation

The Marko–Siggia force–extension formula $\tilde{f}_{\mathrm{MS}}(u) = u + \frac{1}{4(1-u)^2} - \frac{1}{4}$ defines a strictly increasing, strictly convex bijection from relative extension $u \in [0, 1)$ onto $[0, \infty)$ that matches both exact low-force and high-force worm-like chain asymptotics.

**Setting.** For relative extension $u = z / L_c \in [0, 1)$, define the **Marko–Siggia dimensionless force**

$$\tilde{f}_{\mathrm{MS}}(u) = u + \frac{1}{4(1 - u)^2} - \frac{1}{4}.$$

**Theorem.** On the half-open interval $u \in [0, 1)$:

1. **Monotonicity, convexity, and bijectivity:** $\tilde{f}_{\mathrm{MS}}(0) = 0$, $\tilde{f}_{\mathrm{MS}}'(u) = 1 + \frac{1}{2(1-u)^3} > 0$, $\tilde{f}_{\mathrm{MS}}''(u) = \frac{3}{2(1-u)^4} > 0$, and $\lim_{u \to 1^-} \tilde{f}_{\mathrm{MS}}(u) = +\infty$, so $\tilde{f}_{\mathrm{MS}}$ is a $C^\infty$ strictly increasing, strictly convex bijection $[0, 1) \to [0, \infty)$.
2. **Low-force matching:** As $u \to 0^+$, $\tilde{f}_{\mathrm{MS}}(u) = \frac{3}{2} u + \frac{3}{4} u^2 + O(u^3)$, so its inverse satisfies $u(\tilde{f}) = \frac{2}{3}\tilde{f} + O(\tilde{f}^2)$.
3. **High-force matching:** As $u \to 1^-$, $(1 - u)^2 \tilde{f}_{\mathrm{MS}}(u) \to 1/4$, so $1 - u(\tilde{f}) \sim \frac{1}{2}\tilde{f}^{-1/2}$ as $\tilde{f} \to \infty$.

## Depends on

- [Bending Hamiltonian and persistence length of the worm-like chain](worm-like-chain-bending-hamiltonian-and-persistence-length.md)
- [Small-force and large-force elasticity of the worm-like chain](worm-like-chain-force-extension-asymptotics.md)

## Proof depends on

- [Small-force and large-force elasticity of the worm-like chain](worm-like-chain-force-extension-asymptotics.md)

## Sources

- J. F. Marko and E. D. Siggia, "Stretching DNA", *Macromolecules* 28(26) (1995), 8759–8770, Sec. II, Eq. (7). <https://doi.org/10.1021/ma00130a008>
