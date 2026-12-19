# Ergodicity of volume-preserving Anosov flows and mixing of contact Anosov flows

Every $C^2$ volume-preserving Anosov flow on a closed connected manifold is ergodic and hence topologically transitive, and every $C^2$ contact Anosov flow on a closed connected manifold is topologically mixing and strongly mixing with respect to its contact Liouville measure.

Let $M$ be a closed connected smooth manifold and let $\varphi_t = e^{tX}$ be a smooth Anosov flow on $M$.

**Theorem (Anosov–Sinai, Plante).**

**Volume-preserving ergodicity.** If $\varphi_t$ preserves a smooth probability measure $\mu$ with strictly positive smooth density on $M$, then $\varphi_t$ is **ergodic** with respect to $\mu$: every measurable $\varphi_t$-invariant set $A \subset M$ satisfies $\mu(A) \in \{0, 1\}$. In particular, $\mu$-almost every orbit is dense in $M$, so $\varphi_t$ is topologically transitive.

**Mixing of contact Anosov flows.** If $\varphi_t$ is a contact Anosov flow with contact form $\alpha$ and normalized contact Liouville probability measure $\mu_\alpha$, then the joint distribution $E_s \oplus E_u = \ker \alpha$ is nowhere integrable, $\varphi_t$ is not a constant-roof suspension flow, and $\varphi_t$ is both **topologically mixing** and **strongly mixing** with respect to $\mu_\alpha$:

$$
\lim_{t \to \pm\infty} \int_M (f \circ \varphi_t)\,g\,d\mu_\alpha = \left(\int_M f\,d\mu_\alpha\right)\left(\int_M g\,d\mu_\alpha\right) \qquad \text{for all } f, g \in L^2(M, \mu_\alpha).
$$

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)
- [Contact Anosov flow](contact-anosov-flow.md)

## Proof depends on

- [Strong and weak foliations of an Anosov flow](strong-and-weak-foliations-of-an-anosov-flow.md)
- [Absolute continuity of strong holonomies of an Anosov flow](absolute-continuity-of-strong-holonomies.md)
- [Restrictions of the contact form and its derivative to Anosov leaves](contact-form-on-strong-and-weak-leaves.md)

## Expansion

The first paragraph concerns $C^2$ flows. The detailed assertions and the leaf results linked here use smooth flows. Keep the regularity thresholds separate: a quantitative theorem for $C^4$ flows does not supply the $C^2$ assertion.

- For volume ergodicity, establish the local product and absolute continuity results at the required regularity. In the Hopf argument identify forward and backward time averages almost everywhere, use constancy along strong leaves and flow lines, then pass from almost-everywhere local constancy to constancy on the connected manifold. Use full support to obtain dense typical orbits.
- For contact flows, identify the contact hyperplane using the restrictions to the strong leaves. Separate the obstruction to integrability from the exclusion of constant-roof suspensions. Record the precise mixing alternative and the measure-theoretic step to the Kolmogorov property; topological mixing alone is not that step.
- For the smooth case, relate mixing for normalized contact volume to the two time directions and $L^2$ correlations, then use full support for topological mixing. Supply the corresponding contact mixing argument at $C^2$ regularity separately.

## Sources

- D. V. Anosov and Ya. G. Sinai, *Some smooth ergodic systems*, Russian Math. Surveys 22 (1967), no. 5, 103–167, [DOI: 10.1070/RM1967v022n05ABEH001228](https://doi.org/10.1070/RM1967v022n05ABEH001228) (not read; unverified).
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, Theorem 20.4.1, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187) (not read; unverified).
- J. F. Plante, *Anosov flows*, Amer. J. Math. 94 (1972), no. 3, 729–754, Theorem 1.8, [DOI: 10.2307/2373755](https://doi.org/10.2307/2373755) (not read; unverified).
- K. Burns and A. Wilkinson, [*On the ergodicity of partially hyperbolic systems*](https://sites.math.northwestern.edu/~burns/papers/bwilk2/annalsversion.pdf#page=2), author manuscript of 10 October 2006, Introduction, pp. 1–2, for the Anosov flow convention and the account of absolute continuity and volume ergodicity at $C^2$ regularity.
- C. Liverani, [*On contact Anosov flows*](https://annals.math.princeton.edu/wp-content/uploads/annals-v159-n3-p06.pdf), Ann. of Math. (2) 159 (2004), no. 3, 1275–1312, §2, pp. 1277–1279, for the $C^4$ setting of Theorem 2.4; Appendix B, Lemma B.2, p. 1301, for the restrictions of the forms and Corollary B.6, p. 1302, for mixing of the smooth contact flow with respect to contact volume.
