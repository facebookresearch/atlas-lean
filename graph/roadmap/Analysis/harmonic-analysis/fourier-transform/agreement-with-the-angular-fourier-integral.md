# The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²

For $f \in L^1(\mathbb{R})$ let $\hat f(\omega) = \int_{\mathbb{R}} f(t)\, e^{-i\omega t}\, dt$. Let $\mathcal{F} : L^2(\mathbb{R}) \to L^2(\mathbb{R})$ be the Fourier transform on square-integrable functions, the unique bounded linear operator with $\|\mathcal{F} f\|_2^2 = 2\pi\|f\|_2^2$ that extends the integral transform from a subspace of $L^1(\mathbb R)\cap L^2(\mathbb R)$ dense in $L^2(\mathbb R)$ (for example the Schwartz functions). Then for every $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$,

$$\mathcal{F} f = \hat f \quad \text{almost everywhere.}$$

The everywhere-defined continuous function $\hat f$ is a representative of the class $\mathcal F f$. Other representatives need only agree almost everywhere. In particular $\hat f\in L^2(\mathbb R)$ and $\|\hat f\|_2^2=2\pi\|f\|_2^2$.

## Depends on

- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): complex functions modulo equality almost everywhere.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../continuous-character-fourier-integrals/fourier-integral.md): for each $\omega$ use the character $t\mapsto e^{i\omega t}$ on the additive real line.
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the pointwise integral gives one representative of the transformed class, not prescribed values for every representative.
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Schwartz functions and their seminorm topology](../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md): one possible initial dense subspace.

## Proof depends on

- [Parseval equality for the angular Fourier integral on L¹ ∩ L²](parseval-for-the-angular-fourier-integral.md): the norm identity for the integral alone, before comparison with the extension.
- [Schwartz density for finite $L^p$ exponents](../../distributions/schwartz-space/schwartz-density-for-finite-lp-exponents.md): take complex values and $p=2$ on the real line. Schwartz functions are also integrable by rapid decay.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the integrable majorant $|f(t)|$ gives continuity as the frequency varies.
- [Almost-everywhere equality preserves the Fourier integral](../continuous-character-fourier-integrals/fourier-integral-congr-ae.md): the integral is independent of the chosen representative.
- [Additivity of character Fourier integrals on the integrable domain](../continuous-character-fourier-integrals/fourier-integral-add.md): linearity on integrable inputs together with scalar homogeneity.
- [Complex scalar homogeneity of the totalized Fourier integral](../continuous-character-fourier-integrals/fourier-integral-const-smul.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): the target is complete for $p=2$.
- [Unique bounded extension of a bounded linear map from a dense subspace](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md): the initial dense subspace lies inside $L^1\cap L^2$, given the $L^2$ norm.

## Sources

- Martin Vetterli, Jelena Kovačević and Vivek K. Goyal, *Foundations of Signal Processing*, Cambridge University Press, free version 1.1 (May 2014), [§4.4.1, Definition 4.10, (4.40a), p. 360](https://www.fourierandwavelets.org/FSP_v1.1_2014.pdf#page=351) for the angular convention, [§4.4.2, p. 361 and footnote 83](https://www.fourierandwavelets.org/FSP_v1.1_2014.pdf#page=352) for existence and continuity of the integral on $L^1$, [§4.4.2, p. 363 and footnote 85](https://www.fourierandwavelets.org/FSP_v1.1_2014.pdf#page=354) for extension from the dense intersection, and [§4.4.3, (4.71a) and the paragraph after (4.71b), p. 371](https://www.fourierandwavelets.org/FSP_v1.1_2014.pdf#page=362) for Parseval on the intersection and its extension to $L^2$.
