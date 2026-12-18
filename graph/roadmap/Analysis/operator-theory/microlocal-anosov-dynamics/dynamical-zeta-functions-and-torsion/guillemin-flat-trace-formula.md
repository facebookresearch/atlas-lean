# Atiyah–Bott–Guillemin flat-trace formula for Anosov flows

For a smooth Anosov flow $\varphi_t$ on a closed manifold $M$ lifted to a smooth vector bundle $\mathcal{E} \to M$, the distributional flat trace of $\varphi_{-t}^*$ on $(0, \infty)$ is well-defined by wavefront transversality to the diagonal and equals a Dirac comb supported on closed-orbit periods weighted by Poincaré return determinants.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$ and let $\mathcal{E} \to M$ be a smooth complex vector bundle equipped with a smooth one-parameter group of bundle-automorphism pullbacks $\varphi_{-t}^* : C^\infty(M; \mathcal{E}) \to C^\infty(M; \mathcal{E})$ covering $\varphi_t$ (so $(\varphi_{-t}^* s)(x) = \mathcal{A}_{x,t}(s(\varphi_{-t}(x)))$ for smooth fiber isomorphisms $\mathcal{A}_{x,t} : \mathcal{E}_{\varphi_{-t}(x)} \to \mathcal{E}_x$). Let $\mathcal{P}$ denote the set of primitive periodic orbits $\gamma$ of $\varphi_t$ with primitive period $\ell(\gamma) > 0$, linearized forward Poincaré return map $\mathcal{P}_\gamma := d\varphi_{\ell(\gamma)}(x_\gamma)|_{E_s(x_\gamma) \oplus E_u(x_\gamma)}$, and pullback monodromy $\mathcal{M}_{\gamma, \mathcal{E}}^{-1} := \mathcal{A}_{x_\gamma, \ell(\gamma)} : \mathcal{E}_{x_\gamma} \to \mathcal{E}_{x_\gamma}$ around $\gamma$ (for a flat bundle $E_\rho$ with parallel transport, $\mathcal{M}_{\gamma, E_\rho}^{-1}$ is the monodromy $\rho(\gamma)$ in the conjugate-invariant convention matching $\zeta_{R,\rho}$).

**Theorem (Atiyah–Bott–Guillemin flat trace).** Let $K(t, x, y)$ be the Schwartz kernel of the operator $(t, f) \mapsto \varphi_{-t}^* f$ restricted to $(0, \infty) \times M \times M$, and let $\iota(t, x) = (t, x, x)$ be the diagonal embedding. Because every periodic orbit of an Anosov flow is nondegenerate ($\det(I - \mathcal{P}_\gamma^{-m}) \neq 0$), $\mathrm{WF}(K)$ is disjoint from the conormal bundle $N^*\{(t, x, x) : t > 0\}$, so the **flat trace** $\operatorname{tr}^\flat(\varphi_{-t}^*|_{\mathcal{E}}) := \pi_*(\iota^* \operatorname{tr}_{\mathcal{E}} K) \in \mathcal{D}'((0, \infty))$ is well-defined and satisfies

$$
\operatorname{tr}^\flat\bigl(\varphi_{-t}^*\big|_{\mathcal{E}}\bigr) = \sum_{\gamma \in \mathcal{P}} \sum_{m=1}^\infty \frac{\ell(\gamma)\,\operatorname{tr}(\mathcal{M}_{\gamma, \mathcal{E}}^{-m})}{|\det(I - \mathcal{P}_\gamma^{-m})|}\,\delta\bigl(t - m\ell(\gamma)\bigr)
$$

in $\mathcal{D}'((0, \infty))$, where the sum is locally finite because only finitely many periodic orbits have period below any bound $T_0 > 0$. (When $\varphi_t$ preserves a smooth volume form, $\det \mathcal{P}_\gamma = 1$, so $|\det(I - \mathcal{P}_\gamma^{-m})| = |\det(I - \mathcal{P}_\gamma^m)|$.)

## Depends on

- [Hyperbolicity and finiteness of periodic orbits for Anosov flows](../anosov-and-contact-flows/periodic-orbit-nondegeneracy-and-poincare-map.md)
- [Pullback of distributions and wavefront set bound](../../../distributions/wavefront-sets/pullback-of-distributions-and-wavefront-set.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)

## Proof depends on

- [Hyperbolicity and finiteness of periodic orbits for Anosov flows](../anosov-and-contact-flows/periodic-orbit-nondegeneracy-and-poincare-map.md)
- [Pullback of distributions and wavefront set bound](../../../distributions/wavefront-sets/pullback-of-distributions-and-wavefront-set.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)

## Sources

- V. Guillemin, *Lectures on spectral theory of elliptic operators*, Duke Math. J. 44 (1977), no. 3, 485–517, §II.7, [DOI: 10.1215/S0012-7094-77-04422-2](https://doi.org/10.1215/S0012-7094-77-04422-2).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, Lemma 2.2 and Appendix B, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
