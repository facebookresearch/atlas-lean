# Flat Fourier limit of a concentrating Gaussian

Use the angular Fourier transform $\widehat f(k)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-ik\cdot x}f(x)\,dx$ with ordinary Lebesgue volume. For $\varepsilon>0$ put

$$
 g_\varepsilon(x)=(2\pi\varepsilon)^{-n/2}e^{-|x|^2/(2\varepsilon)}.
$$

Its transform is $\widehat g_\varepsilon(k)=(2\pi)^{-n/2}e^{-\varepsilon |k|^2/2}$. As $\varepsilon\downarrow0$,

$$
 g_\varepsilon\longrightarrow\delta_0,\qquad \widehat g_\varepsilon\longrightarrow (2\pi)^{-n/2}
$$

as tempered distributions. Explicitly, for every smooth complex test whose derivatives of every order decay faster than any inverse power, the spatial pairing tends to its value at zero, and the frequency pairing tends to $(2\pi)^{-n/2}$ times its integral. The pairings are integration of the product without conjugation.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../../continuous-character-fourier-integrals/fourier-integral.md): use the inverse of the angular character and the stated scalar normalization.
- [Weak-star topology on the continuous dual](../../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

- [Angular Fourier transform of a positive-definite matrix Gaussian](angular-fourier-transform-of-a-matrix-gaussian.md): take $A=\varepsilon^{-1}I$ and multiply by the normalizing constant.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): in the spatial pairing substitute $x=\sqrt{\varepsilon}y$.
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): after spatial rescaling the fixed Gaussian dominates the bounded test, while in frequency the integrable absolute test dominates up to a constant.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=18), §11.5, concentrating Gaussian and the two distributional limits immediately after Proposition 11.26, printed p. 304; §11.4, (11.11), p. 298.
