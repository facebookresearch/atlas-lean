# The spectral module right-Kan recipe sends prestack colimits to limits

Fix Grothendieck universes $\mathcal U\subset\mathcal V\subset\mathcal W$. Let $\mathrm{Aff}_{\mathrm{sp}}$ be the $\mathcal V$-small opposite of the category of $\mathcal U$-small connective commutative ring spectra, and take prestacks with values in $\mathcal V$-small spaces. For a prestack $X$ put
$$D_{\mathrm{qc}}(X)=\lim_{(\operatorname{Spec}R\to X)\in(\mathrm{Aff}_{\mathrm{sp}}/X)^{\mathrm{op}}}\operatorname{Mod}_R,$$
with derived extension of scalars along the corresponding ring maps. This is the pointwise right Kan extension of the affine module functor along the opposite Yoneda embedding. For a $\mathcal V$-small diagram $(X_i)$ of prestacks, the canonical map $D_{\mathrm{qc}}(\operatorname{colim}_i X_i)\to\lim_i D_{\mathrm{qc}}(X_i)$ is an equivalence in $\mathrm{Cat}_{\mathcal W}$, the infinity-category of $\mathcal W$-small infinity-categories. On a representable $\operatorname{Spec}R$ the formula gives $\operatorname{Mod}_R$.

## Proof sketch

The prestack category is the free V-cocompletion of the affine test category. Regard the affine module functor as a covariant functor into Cat_W^op, which has the necessary V-small colimits. Its colimit extension is characterized by the full presheaf universal property. Taking opposites identifies its value with the full limit over affine maps into the prestack, precisely the prescribed right-Kan formula; the universal property then gives the displayed colimit-to-limit comparison.

## Depends on

- [Spectral prestack on connective commutative ring spectra](spectral-prestack.md)
- [Full affine diagram of spectral module categories](spectral-affine-module-diagram.md)
- [Quasi-coherent infinity-category of a spectral prestack](spectral-quasi-coherent-infinity-category.md)

## Proof depends on

- [Presheaves are the free small-colimit completion](../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-free-cocompletion.md)
- [Representables generate presheaves under small colimits](../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-generated-by-representables.md)
- [Pointwise left Kan extension](../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)

## Sources

- Dennis Gaitsgory and Nick Rozenblyum, A Study in Derived Algebraic Geometry, Volume I, Mathematical Surveys and Monographs 221, AMS (2017), Chapter I.3 — [source edition](https://people.mpim-bonn.mpg.de/gaitsgde/Book/QCoh.pdf), §1.1.3–§1.1.4, right-Kan-extension formula; the categorical recipe is model-independent.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Theorem 5.1.5.6 and the Yoneda-density/left-Kan formula.
