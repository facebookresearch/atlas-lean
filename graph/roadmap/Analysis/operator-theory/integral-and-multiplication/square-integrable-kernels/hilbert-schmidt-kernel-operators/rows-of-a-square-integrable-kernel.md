# Almost every row of a square-integrable kernel is square-integrable

Let $(X,\mathcal A,\mu)$ and $(Y,\mathcal B,\nu)$ be measure spaces with [σ-finite](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) measures $\mu$ and $\nu$, let $\mu\otimes\nu$ be the [product measure](../../../../../MeasureTheory/integration/iterated-integrals/product-measure-vertical.md) on the [product σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md) $\mathcal A\otimes\mathcal B$, and let $N:X\times Y\to\mathbb C$ be [measurable](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) for $\mathcal A\otimes\mathcal B$ with

$$\|N\|_2^2=\int_{X\times Y}|N|^2\,d(\mu\otimes\nu)<\infty .$$

For $x\in X$ let $N_x:Y\to\mathbb C$, $N_x(y)=N(x,y)$, be the row of $N$ at $x$, and put $\|N_x\|_2^2=\int_Y|N(x,y)|^2\,d\nu(y)\in[0,\infty]$, where the integrals of nonnegative functions are [Lebesgue integrals](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md) with values in $[0,\infty]$. Then for [$\mu$-almost every](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) $x\in X$ the row $N_x$ is square-integrable for $\nu$, so that its class lies in the [space $L^2(Y,\nu;\mathbb C)$](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md); the function $x\mapsto\|N_x\|_2^2$ is $\mu$-integrable; and

$$\int_X\|N_x\|_2^2\,d\mu(x)=\|N\|_2^2 .$$

## Depends on

- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Product measure by vertical sections](../../../../../MeasureTheory/integration/iterated-integrals/product-measure-vertical.md)
- [Product σ-algebra from coordinate projections](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Measurability of sections of a set](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/sections-measurable.md): for each $x\in X$ the map $y\mapsto(x,y)$ is measurable, since the preimage of a set in $\mathcal A\otimes\mathcal B$ is its section at $x$.
- [Composition of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md) and [Continuous maps are Borel measurable](../../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): every row $N_x$, its modulus squared $|N_x|^2$, and $|N|^2$ are measurable.
- [Partial integrals of jointly measurable functions against an s-finite measure are measurable](../../../../../Biology/epidemiology/stochastic-epidemic-models/stochastic-sir-epidemic-and-its-law-of-large-num/measurable-lintegral-of-uncurry.md): applied to $|N|^2$, it makes $x\mapsto\|N_x\|_2^2$ measurable.
- [Tonelli's theorem as a product integral](../../../../../MeasureTheory/integration/iterated-integrals/lintegral-prod.md): applied to $|N|^2$, it gives $\int_X\|N_x\|_2^2\,d\mu(x)=\|N\|_2^2<\infty$ in $[0,\infty]$, so that the measurable function $x\mapsto\|N_x\|_2^2$ is integrable.
- [A nonnegative function with finite integral is finite almost everywhere](../../../../../Probability/concentration-inequalities/markov-s-inequality/ae-lt-top.md): applied to $x\mapsto\|N_x\|_2^2$, it gives $\|N_x\|_2<\infty$ for $\mu$-almost every $x$.
- [Strongly measurable and measurable functions into a second-countable space](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/strongly-measurable-iff-measurable.md): each row $N_x$, being measurable, is strongly measurable, as membership in $L^2(Y,\nu;\mathbb C)$ requires.

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), lecture notes, 2018–2019, §1.4, example (3), pp. 36–37 (rows of the kernel and the identity, by Fubini's theorem for σ-finite measures).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=175), Graduate Studies in Mathematics 157, AMS, 2014, §6.3, (6.12) and (6.14), p. 163, for $X=Y$ and $\mu=\nu$: the squared norm of the kernel is written as the iterated integral of $|K(x,y)|^2$, first over $y$ and then over $x$.
