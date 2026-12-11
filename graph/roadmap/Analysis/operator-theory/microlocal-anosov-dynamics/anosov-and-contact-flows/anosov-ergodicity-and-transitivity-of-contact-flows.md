# Ergodicity of volume-preserving Anosov flows and mixing of contact Anosov flows

Every $C^2$ volume-preserving Anosov flow on a closed connected manifold is ergodic and hence topologically transitive, and every $C^2$ contact Anosov flow on a closed connected manifold is topologically mixing and strongly mixing with respect to its contact Liouville measure.

Let $M$ be a closed connected smooth manifold and let $\varphi_t = e^{tX}$ be a smooth Anosov flow on $M$.

**Theorem (Anosov–Sinai, Plante).**

**Volume-preserving ergodicity.** If $\varphi_t$ preserves a smooth probability measure $\mu$ with strictly positive smooth density on $M$, then $\varphi_t$ is **ergodic** with respect to $\mu$: every measurable $\varphi_t$-invariant set $A \subset M$ satisfies $\mu(A) \in \{0, 1\}$. In particular, $\mu$-almost every orbit is dense in $M$, so $\varphi_t$ is topologically transitive.

**Mixing of contact Anosov flows.** If $\varphi_t$ is a contact Anosov flow with contact form $\alpha$ and normalized contact Liouville probability measure $\mu_\alpha$, then the joint distribution $E_s \oplus E_u = \ker \alpha$ is nowhere integrable, $\varphi_t$ is not a constant-roof suspension flow, and $\varphi_t$ is both **topologically mixing** and **strongly mixing** with respect to $\mu_\alpha$:

$$
\lim_{t \to \pm\infty} \int_M (f \circ \varphi_t)\,g\,d\mu_\alpha = \left(\int_M f\,d\mu_\alpha\right)\left(\int_M g\,d\mu_\alpha\right) \qquad \text{for all } f, g \in L^2(M, \mu_\alpha).
$$

## Expansion

A complete expansion of these ergodicity and mixing theorems should break down into:

- **Stable and unstable manifold theorem for Anosov flows:** construct local and global smooth stable/unstable leaves $W^s(x), W^u(x)$ tangent to $E_s, E_u$ with local product structure.
- **Absolute continuity of stable and unstable holonomies:** prove that for $C^2$ Anosov flows, holonomy maps along $W^s$ and $W^u$ preserve sets of Riemannian measure zero.
- **Hopf argument:** prove that forward and backward Birkhoff averages of continuous functions are constant along $W^s$ and $W^u$ leaves respectively, deduce local constancy almost everywhere via absolute continuity, and use connectedness of $M$ to conclude ergodicity.
- **Plante's alternative and K-property:** show that a transitive Anosov flow fails to be topologically mixing only if $E_s \oplus E_u$ is jointly integrable (yielding a constant-roof suspension); contact non-integrability ($d\alpha|_{\ker \alpha}$ nondegenerate) rules this out and yields the Kolmogorov property and strong mixing.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)
- [Contact Anosov flow](contact-anosov-flow.md)

## Proof depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)
- [Contact and Reeb properties of the canonical Liouville form on $SM$](geodesic-vector-field-is-reeb-field.md)

## Sources

- D. V. Anosov and Ya. G. Sinai, *Some smooth ergodic systems*, Russian Math. Surveys 22 (1967), no. 5, 103–167, [DOI: 10.1070/RM1967v022n05ABEH001228](https://doi.org/10.1070/RM1967v022n05ABEH001228).
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, Theorem 20.4.1, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187).
- J. F. Plante, *Anosov flows*, Amer. J. Math. 94 (1972), no. 3, 729–754, Theorem 1.8, [DOI: 10.2307/2373755](https://doi.org/10.2307/2373755).
