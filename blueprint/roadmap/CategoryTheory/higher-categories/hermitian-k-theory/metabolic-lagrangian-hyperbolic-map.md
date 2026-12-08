# The metabolic-to-hyperbolic Lagrangian functor

Let $(\mathcal C,Q)$ be a small Poincaré $\infty$-category with duality $D=D_Q$. For an arrow $f\colon w\to x$, write $c=\operatorname{cofib}(f)$. The Poincaré functor $\operatorname{lag}\colon\operatorname{Met}(\mathcal C,Q)\to\operatorname{Hyp}(\mathcal C)$ sends $f$ to $(w,Dc)$, with $Dc\simeq\operatorname{fib}(Dx\to Dw)$. Its hermitian refinement is the composite of maps of spectra

$$
\operatorname{fib}\bigl(Q(x)\to Q(w)\bigr)
\longrightarrow \operatorname{fib}\bigl(B_Q(x,w)\to B_Q(w,w)\bigr)
\simeq B_Q(c,w)
\simeq \operatorname{map}_{\mathcal C}(w,Dc)
= Q_{\mathrm{hyp}}(w,Dc).
$$

## Construction

Polarize the form on $x$ and restrict the second variable along $f$. This is compatible with polarization on $w$ and thus gives a map of fibers, retaining the specified nullhomotopy. Exactness of the bilinear cross-effect gives the cofiber formula. Symmetry and representability give the comparison with the quadratic value $Q_{\mathrm{hyp}}$. The metabolic dual of $f$ is $Dc\to Dx$, whose cofiber is $Dw$ by exactness of $D$. The duality comparison induced by the refinement thus identifies $\operatorname{lag}(D_{\mathrm{met}}f)$ with $(Dc,w)$ by coherent biduality. This is the hyperbolic swap, so the functor is Poincaré.

## Depends on

- [Poincaré infinity-categories](poincare-infinity-category.md)
- [Hyperbolic Poincaré categories](hyperbolic-poincare-category.md)
- [Metabolic Poincaré categories](metabolic-poincare-category.md)
- [The mapping spectrum of a stable infinity-category](../stable-infinity-categories/mapping-spectrum.md)

## Proof depends on

- [Exact functors between stable infinity-categories](../stable-infinity-categories/exact-functor-characterization.md)

## Sources

- B. Calmès et al., [*Hermitian K-theory for stable infinity-categories I: Foundations*](https://doi.org/10.1007/s00029-022-00758-2), *Selecta Mathematica*, Construction 2.3.8 ([checked arXiv edition](https://arxiv.org/abs/2009.07223), printed p. 37).
- B. Calmès et al., [*Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity*](https://doi.org/10.4310/acta.2025.n235.n2.a1), *Acta Mathematica* **235** (2025), §3.1 ([checked arXiv edition](https://arxiv.org/abs/2009.07224v5)): $\operatorname{lag}$ is the restriction of $p_{\mathrm{hyp}}$ to the metabolic category.
