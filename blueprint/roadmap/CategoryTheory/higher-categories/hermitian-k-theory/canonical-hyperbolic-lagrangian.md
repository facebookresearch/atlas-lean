# The canonical hyperbolic-to-metabolic functor

Let $(\mathcal C,Q)$ be a small Poincaré $\infty$-category with duality $D=D_Q$. The Poincaré functor
$\operatorname{can}:\operatorname{Hyp}(\mathcal C)\to\operatorname{Met}(\mathcal C,Q)$ sends
$(x,y)$ to the first-summand inclusion $x\to x\oplus Dy$. Its hermitian refinement is the composite of maps of spectra

$$
\operatorname{map}_{\mathcal C}(x,y)
\simeq B_Q(x,Dy)
\simeq \operatorname{fib}\bigl(Q(x\oplus Dy)\to Q(x)\oplus Q(Dy)\bigr)
\longrightarrow \operatorname{fib}\bigl(Q(x\oplus Dy)\to Q(x)\bigr).
$$

## Construction

Representability of the cross-effect $B_Q$ and coherent biduality give the first equivalence. The second is the cross-effect splitting. The last map of fibers is induced by the projection $Q(x)\oplus Q(Dy)\to Q(x)$. Exactness of the duality identifies $D_{\operatorname{met}}\bigl(x\to x\oplus Dy\bigr)$ with the first-summand inclusion $y\to y\oplus Dx$: the fiber of $D(x\oplus Dy)\to Dx$ is $DDy\simeq y$. The comparison induced by the hermitian refinement is this identification with the hyperbolic swap duality, so the functor is Poincaré.

## Depends on

- [Poincaré infinity-categories](poincare-infinity-category.md)
- [Hyperbolic Poincaré categories](hyperbolic-poincare-category.md)
- [Metabolic Poincaré categories](metabolic-poincare-category.md)
- [The mapping spectrum of a stable infinity-category](../stable-infinity-categories/mapping-spectrum.md)

## Proof depends on

- [Exact functors between stable infinity-categories](../stable-infinity-categories/exact-functor-characterization.md)

## Sources

- B. Calmès et al., [*Hermitian K-theory for stable infinity-categories I: Foundations*](https://doi.org/10.1007/s00029-022-00758-2), *Selecta Mathematica*, Construction 2.3.8 ([checked arXiv edition](https://arxiv.org/abs/2009.07223), printed p. 37).
- B. Calmès et al., [*Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity*](https://doi.org/10.4310/acta.2025.n235.n2.a1), *Acta Mathematica* **235** (2025), §3.1 ([checked arXiv edition](https://arxiv.org/abs/2009.07224v5)): $\operatorname{can}$ is the factorization of $i_{\mathrm{hyp}}$ through the metabolic category.
