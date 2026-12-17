# Guillarmou–Lefeuvre local marked-length-spectrum rigidity for Anosov manifolds

If $(M, g_0)$ is a closed surface with Anosov geodesic flow, or a closed manifold of dimension $n \ge 3$ with Anosov geodesic flow and nonpositive sectional curvature, then every smooth metric $g$ sufficiently $C^N$-close to $g_0$ with the same marked length spectrum is isometric to $g_0$: $\psi^* g = g_0$ for some diffeomorphism $\psi$.

Let $(M, g_0)$ be either a closed smooth Riemannian surface with Anosov geodesic flow, or a closed smooth Riemannian manifold of dimension $n \ge 3$ with Anosov geodesic flow and nonpositive sectional curvature.

**Theorem (Guillarmou–Lefeuvre).** Let $N > 3n/2 + 8$. There exists $\varepsilon > 0$ such that if $g$ is any smooth Riemannian metric on $M$ satisfying

$$
\|g - g_0\|_{C^N(M)} < \varepsilon \qquad \text{and} \qquad \mathcal{L}_g(c) = \mathcal{L}_{g_0}(c) \quad \text{for all } c \in \mathcal{C},
$$

then there exists a diffeomorphism $\psi : M \to M$ such that $\psi^* g = g_0$.

## Expansion

- **Solenoidal gauge.** For an integer $N>3n/2+8$, choose $\alpha\in(0,1)$ with $N-1+\alpha>3n/2+8$. Smallness in $C^N$ implies smallness in $C^{N-1,\alpha}$. Establish the slice construction cited in Guillarmou–Lefeuvre, Lemma 4.1: find a diffeomorphism $\psi$ near the identity, homotopic to it, such that $h=\psi^*g-g_0$ is divergence-free with respect to $g_0$ and small in $C^{N-1,\alpha}$. This gives smallness in $H^{N_0}$ for $3n/2+8<N_0<N-1+\alpha$, as needed for absorption.
- **Nonlinear estimate, positive Livšic, and constant mode.** The normalized length Taylor estimate controls orbit averages. Its structural-stability input is the $C^2$ map $X\mapsto\theta_X$ into $C^0(S_{g_0}M)$ from de la Llave–Marco–Moriyón, Appendix A, used in Proposition 2.1 to bound derivatives of the normalized periods uniformly. The estimate does not give an identity $\pi_2^*h=X_{g_0}u+Q(h)$ with a quadratic Hölder or Sobolev bound on $Q(h)$. The 2019 proof instead uses the X-ray sign and positive Livšic theory (Proposition 4.5) to obtain a nonnegative Hölder representative $F=\pi_2^*h+X_{g_0}u$. Account for that cohomological input and its Hölder bound. The Liouville mean estimate gives quadratic control when the spectra agree; the fiberwise trace identity and its relation to the first variation of volume are separate from that estimate.
- **Normal-operator bootstrap.** The negative Sobolev estimate supplies the stability bound with an explicit mean term. Apply it to the divergence-free tensor $h$, not to $F$, which is an observable on the unit tangent bundle rather than a solenoidal tensor. Then justify $\Pi X_{g_0}u=0$ at the available regularity, so that $\Pi\pi_2^*h=\Pi F$, and use invariance of Liouville measure to identify the $L^1$ norm of $F$ with the mean of $\pi_2^*h$. Here $\Pi$ acts on unit tangent bundle observables, whereas $\Pi_2^{g_0}=\pi_{2*}\Pi\pi_2^*$ acts on tensors. Combine the quadratic mean bound and Hölder control by interpolation, then use smallness in $H^{N_0}$ with $N_0>3n/2+8$ to absorb the resulting bound and force $h=0$ (Section 4.3, equations (4.5)–(4.11)).

## Depends on

- [Marked length spectrum and the Burns–Katok rigidity conjecture](marked-length-spectrum-and-burns-katok-conjecture.md)
- [First variation of the marked length spectrum](first-variation-of-marked-length-spectrum.md)
- [Guillarmou's microlocal X-ray normal operator on Anosov manifolds](guillarmou-x-ray-normal-operator-on-anosov-manifolds.md)
- [Solenoidal injectivity on closed manifolds of nonpositive curvature](s-injectivity-nonpositive-curvature-closed-manifolds.md)

## Proof depends on


- [First variation of the marked length spectrum](first-variation-of-marked-length-spectrum.md)
- [Guillarmou's microlocal X-ray normal operator on Anosov manifolds](guillarmou-x-ray-normal-operator-on-anosov-manifolds.md)
- [Solenoidal injectivity on closed manifolds of nonpositive curvature](s-injectivity-nonpositive-curvature-closed-manifolds.md)
- [Solenoidal injectivity of all orders on Anosov surfaces](s-injectivity-anosov-surfaces-all-orders.md)
- [Uniform quadratic remainder for normalized marked lengths](normalized-marked-length-taylor-bound.md)
- [Marked length domination gives nonnegative X-ray averages](marked-length-domination-x-ray-sign.md)
- [Liouville mean bound from normalized marked lengths](marked-length-liouville-mean-bound.md)
- [Negative Sobolev estimate for solenoidal two-tensors](solenoidal-x-ray-negative-sobolev-bound.md)

## Sources

- C. Guillarmou and T. Lefeuvre, *The marked length spectrum of Anosov manifolds*, Ann. of Math. (2) 190 (2019), no. 1, 321–344, Theorem 1 and Corollary 1.1, [DOI: 10.4007/annals.2019.190.1.6](https://doi.org/10.4007/annals.2019.190.1.6).
- C. Guillarmou, G. Knieper, and T. Lefeuvre, *Geodesic stretch, pressure metric and marked length spectrum rigidity*, Ergodic Theory Dynam. Systems 42 (2022), no. 3, 974–1022, [DOI: 10.1017/etds.2021.75](https://doi.org/10.1017/etds.2021.75).
