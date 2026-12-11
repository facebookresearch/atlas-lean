# Kac–Schwarz operator and Sato Grassmannian characterization of the Airy $\tau$-function

In Sato's infinite-dimensional Grassmannian $\mathrm{Gr}$, the point $W_{\mathrm{Airy}} \subset \mathbb{C}((z^{-1}))$ corresponding to Kontsevich's matrix Airy $\tau$-function is uniquely characterized as the subspace invariant under multiplication by $z^2$ and the Kac–Schwarz differential operator $A$.

Let $\mathcal{H} = \mathbb{C}((z^{-1}))$ be the formal Laurent space with polarization $\mathcal{H}_+ = \mathbb{C}[z]$ and $\mathcal{H}_- = z^{-1}\mathbb{C}\llbracket z^{-1} \rrbracket$. Define the Kac–Schwarz operator

$$A := \frac{1}{2z} \frac{d}{dz} - \frac{1}{4 z^2} + z$$

(satisfying $[z^2, A] = -1$). Consider the basis $\{\Phi_m(z)\}_{m \ge 0}$ appearing in the determinantal expansion of Kontsevich's matrix integral $Z_K(\Lambda)$, normalized so that $\Phi_m(z) = z^m(1 + O(z^{-3}))$ and $\Phi_0(z)$ is the normalized asymptotic expansion of $\sqrt{\frac{z}{\pi}} e^{\frac{2}{3}z^3} \operatorname{Ai}(z^2)$ as $z \to \infty$. Then:

1. the subspace $W_{\mathrm{Airy}} := \operatorname{span}_{\mathbb{C}}\{\Phi_0(z), \Phi_1(z), \dots\} \subset \mathcal{H}$ lies in the big cell of the Sato Grassmannian and is uniquely determined by the two invariance conditions

$$z^2 W_{\mathrm{Airy}} \subseteq W_{\mathrm{Airy}} \qquad \text{and} \qquad A W_{\mathrm{Airy}} \subseteq W_{\mathrm{Airy}};$$

2. invariance under $z^2$ implies that the associated Sato $\tau$-function $\tau_{W_{\mathrm{Airy}}}$ is a $2$-reduced KP (hence KdV) $\tau$-function, while invariance under $A$ implies that $\tau_{W_{\mathrm{Airy}}}$ satisfies the string equation $L_{-1} \tau_{W_{\mathrm{Airy}}} = 0$ and all higher Virasoro constraints $L_m \tau_{W_{\mathrm{Airy}}} = 0$ ($m \ge -1$).

## Depends on

- [Kontsevich's matrix Airy identity and identification with Witten's free energy](matrix-airy-identity-and-kontsevich-expansion.md)
- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)

## Proof depends on

- [Kontsevich's matrix Airy identity and identification with Witten's free energy](matrix-airy-identity-and-kontsevich-expansion.md)
- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)

## Sources

- V. Kac and A. Schwarz, *Geometric interpretation of the partition function of 2D gravity*, Phys. Lett. B 257 (1991), §2–§3, pp. 329–334, [https://doi.org/10.1016/0370-2693(91)91901-7](https://doi.org/10.1016/0370-2693(91)91901-7).
- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §4.3, pp. 19–22, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526).
- M. Mulase, *Algebraic theory of the KP equations*, in *Perspectives in Mathematical Physics*, International Press, 1994, §4–§5, pp. 180–205.
