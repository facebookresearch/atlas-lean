# Coexistence, width and tension of a planar interface

Take $a<0$, $b>0$ and $\kappa>0$ in the symmetric [phase-field energy](../ginzburg-landau-free-energy-and-phase-field-flows.md). Write $f(s)=as^2/2+bs^4/4$ for the bulk density on $\mathbb R$. The gradient contribution to the density for a planar profile $\phi(x)$ is $\kappa\phi'(x)^2/2$, with $x\in\mathbb R$ the normal coordinate.

**Theorem.** The two coexisting bulk compositions, defined by the global minima of $f$, are $-m$ and $m$, where $m=\sqrt{-a/b}$. For any centre $x_0\in\mathbb R$ and orientation $e\in\{-1,1\}$, a smooth stationary interface is

$$
\phi(x)=e m\tanh\!\left(\frac{x-x_0}{w}\right),
\qquad w=\sqrt{\frac{-2\kappa}{a}}.
$$

That is, $\kappa\phi''=f'(\phi)$ everywhere, $\phi(x_0)=0$, and the limits at $-\infty$ and $+\infty$ are $-e m$ and $e m$, respectively. The width convention here is the denominator in the argument of $\tanh$. Equivalently the profile uses the [normalised interface](../../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md) at $z=\sqrt{2}(x-x_0)/w$, multiplied by $e m$. The tension $\gamma$, measured as excess energy per area, satisfies

$$
\gamma=\int_{\mathbb R}\left(f(\phi(x))-f(m)+\frac{\kappa}{2}\phi'(x)^2\right)dx
=\int_{\mathbb R}\kappa\phi'(x)^2\,dx
=\frac{\sqrt{-8\kappa a^3}}{3b}.
$$

## Depends on

- [Gradient energy and its bulk term](../ginzburg-landau-free-energy-and-phase-field-flows.md)
- [Normalised interface profile](../../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md)

## Proof depends on

- [Slope of the normalised profile](../../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-deriv-at-interface-profile.md)
- [Equation for the normalised profile](../../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-deriv-at-deriv-interface-profile.md)
- [Limit on the left](../../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-bot.md)
- [Limit on the right](../../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-top.md)
- [Equipartition for the normalised profile](../../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/deriv-interface-profile-sq.md)
- [Change of variables by an injective map](../../../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Normalised tension integral](../../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/surface-tension-eq.md)

## Expansion

The rescaling from the normalised profile to dimensional variables, the equipartition of the two energy contributions and the excess-energy integral over the whole line follow from the pages listed under Proof depends on by direct computation; no further steps need pages. It remains to compare the dimensional formulas with (3.4)–(3.7) of the source.

## Sources

- Cates, M. E.; Tjhung, E. [*Theories of binary fluid mixtures: from phase-separation kinetics to active emulsions*](https://api.repository.cam.ac.uk/server/api/core/bitstreams/2bf20467-f370-4056-9002-f60e83b75935/content), J. Fluid Mech. 836 (2018), P1. Read as the accepted manuscript, University of Cambridge repository, doi:10.17863/CAM.17827. See §3.1, pp. 5–6, (3.2)–(3.3) for the bulk and gradient terms and §3.2, pp. 6–7, (3.4)–(3.7) for the stationary equation, end conditions and tension convention. The dimensional result is derived here; its width corrects the value following (3.6) in this manuscript.
