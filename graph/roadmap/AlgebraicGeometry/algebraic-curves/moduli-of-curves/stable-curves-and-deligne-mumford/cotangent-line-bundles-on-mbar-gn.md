# Cotangent line bundles $\mathbb{L}_i$ on $\overline{\mathcal{M}}_{g,n}$

For $2g - 2 + n > 0$ and each marking $1 \le i \le n$, the $i$-th tautological cotangent line bundle on $\overline{\mathcal{M}}_{g,n}$ is the invertible sheaf $\mathbb{L}_i := \sigma_i^* \omega_\pi$, whose fibre at a stable marked curve $(C; p_1, \dots, p_n)$ is the Zariski cotangent space $T^*_{p_i} C$.

Let $\pi \colon \overline{\mathcal{C}}_{g,n} \to \overline{\mathcal{M}}_{g,n}$ be the universal stable curve with sections $\sigma_1, \dots, \sigma_n$. Because each section lands in the smooth locus of $\pi$, adjunction yields a canonical isomorphism

$$\mathbb{L}_i = \sigma_i^* \omega_\pi \cong \sigma_i^* \mathcal{O}_{\overline{\mathcal{C}}_{g,n}}(-\sigma_i) \cong \mathcal{N}^\vee_{\sigma_i(\overline{\mathcal{M}}_{g,n}) / \overline{\mathcal{C}}_{g,n}}.$$

Under every graph clutching morphism $\xi_\Gamma \colon \overline{\mathcal{M}}_\Gamma \to \overline{\mathcal{M}}_{g,n}$, if leg $i$ is attached to vertex $x \in V(\Gamma)$ with projection $\operatorname{pr}_x \colon \overline{\mathcal{M}}_\Gamma \to \overline{\mathcal{M}}_{g(x), n(x)}$, the cotangent line bundle pulls back canonically without correction terms:

$$\xi_\Gamma^* \mathbb{L}_i \cong \operatorname{pr}_x^* \mathbb{L}_i^{(x)}.$$

## Depends on

- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](universal-curve-and-forgetful-morphism.md)
- [Relative dualizing sheaf on the universal stable curve](dualizing-sheaf-and-canonical-class-on-universal-curve.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](boundary-clutching-morphisms.md)

## Proof depends on

- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](universal-curve-and-forgetful-morphism.md)
- [Relative dualizing sheaf on the universal stable curve](dualizing-sheaf-and-canonical-class-on-universal-curve.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](boundary-clutching-morphisms.md)

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, pp. 247–252, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- E. Arbarello and M. Cornalba, *Combinatorial and algebro-geometric cohomology classes on the moduli spaces of curves*, J. Algebraic Geom. 5 (1996), §1, pp. 706–710.
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XVII, §2, pp. 556–560, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
