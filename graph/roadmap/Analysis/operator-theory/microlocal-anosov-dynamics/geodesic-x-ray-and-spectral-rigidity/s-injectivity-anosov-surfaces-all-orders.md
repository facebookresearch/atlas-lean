# Solenoidal injectivity of all orders on Anosov surfaces

On every closed oriented smooth Riemannian surface $(M, g)$ whose geodesic flow is Anosov — without any restriction on the sign of the Gaussian curvature — the closed-geodesic X-ray transform $I_m$ is solenoidally injective for symmetric tensors of every order $m \ge 0$.

Let $(M, g)$ be a closed oriented smooth Riemannian surface ($\dim M = 2$) whose unit geodesic flow on $SM$ is Anosov (regions of positive Gaussian curvature may occur, while Klingenberg's theorem guarantees absence of conjugate points).

**Theorem (Paternain–Salo–Uhlmann, Guillarmou).** For every integer $m \ge 0$, the closed-geodesic X-ray transform $I_m$ on $(M, g)$ is $s$-injective: if $f \in C^\infty(M; S^m T^*M)$ integrates to zero over every closed geodesic of $(M, g)$, then $f \equiv 0$ for $m = 0$, and $f = D p$ for some $p \in C^\infty(M; S^{m-1} T^*M)$ for $m \ge 1$.

## Expansion

- **Conjugate points and the index form.** Establish Klingenberg’s absence-of-conjugate-points theorem for closed manifolds with Anosov geodesic flow and derive nonnegativity of the normal-field index form in arbitrary dimension. The linked surface inequality assumes absence of conjugate points; its proof also requires Hopf’s existence theorem for a bounded solution of the Riccati equation.
- **Low orders and the prescribed-mode reduction.** Prove injectivity for functions and solenoidal injectivity for one-forms using the Pestov identity and smooth Livšic. The linked transport estimate supplies the bound for functions; the one-form argument still requires Anosov coercivity of the index form. For higher orders, establish the reduction from the smooth transport equation: remove the raising-operator contribution to the highest mode, test the remaining holomorphic mode against an invariant distribution with that prescribed mode and no lower modes, and reduce the tensor order. Supply the order-two base case for Guillarmou’s induction.
- **Resolvent construction and completion.** Construct the invariant-distribution operator from the regular parts at zero of the forward and backward anisotropic resolvents. Prove the microlocal estimates needed to lift a prescribed holomorphic one-form to an odd invariant distribution, and establish the wavefront bound for the Szegő projector used in the product lemma. Combine the linked commutator and product results with generation by holomorphic one-forms on nonhyperelliptic surfaces, justifying the iterated products and their leading modes. Complete the transport induction and justify passage to a finite nonhyperelliptic normal cover and descent of the potential tensor in the hyperelliptic case.

## Depends on

- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)
- [Smooth Livšic regularity theorem](../anosov-and-contact-flows/smooth-livsic-theorem.md)
- [Pollicott–Ruelle resonant states and wavefront sets](../pollicott-ruelle-resonances-and-mixing/pollicott-ruelle-resonant-states-and-wavefront-set.md)

## Proof depends on


- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)
- [Smooth Livšic regularity theorem](../anosov-and-contact-flows/smooth-livsic-theorem.md)
- [Pollicott–Ruelle resonant states and wavefront sets](../pollicott-ruelle-resonances-and-mixing/pollicott-ruelle-resonant-states-and-wavefront-set.md)
- [Nonnegativity of the surface Pestov index form](pestov-index-form-nonnegativity.md)
- [Pestov transport estimate without conjugate points](pestov-transport-bound-no-conjugate-points.md)
- [Commutator of geodesic transport with the fiberwise Szegő projection](fiber-szego-transport-commutator.md)
- [Microlocal products of Szegő-projected invariant distributions](szego-products-of-invariant-distributions.md)

## Sources


- G. P. Paternain, M. Salo, and G. Uhlmann, *Spectral rigidity and invariant distributions on Anosov surfaces*, J. Differential Geom. 98 (2014), no. 1, 147–181, Theorem 1.1, [DOI: 10.4310/jdg/1406137697](https://doi.org/10.4310/jdg/1406137697).
- C. Guillarmou, *Invariant distributions and X-ray transform for Anosov flows*, J. Differential Geom. 105 (2017), no. 2, 177–208, Theorem 1.1, [DOI: 10.4310/jdg/1486522813](https://doi.org/10.4310/jdg/1486522813).
- W. Klingenberg, *Riemannian manifolds with geodesic flow of Anosov type*, Ann. of Math. (2) 99 (1974), 1–13, [DOI: 10.2307/1971011](https://doi.org/10.2307/1971011).
- C. Guillarmou, "Invariant distributions and X-ray transform for Anosov flows", Journal of Differential Geometry 105 (2017), 177–208, doi:10.4310/jdg/1486522813; arXiv:1408.4732v2, Theorem 1.4 and Section 3.3, Theorem 3.12 and Proposition 3.13.

