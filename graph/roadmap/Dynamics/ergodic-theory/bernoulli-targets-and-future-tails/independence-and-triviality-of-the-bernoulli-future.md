# Independence and triviality of the Bernoulli future

Let $A$ be a nonempty finite discrete alphabet, $p$ a probability law on $A$, and
$\mu=p^{\mathbb N}$ the product law on $X=A^{\mathbb N}$ with indices starting at zero.
Use the product σ-algebra $\mathcal B$ or its $\mu$-completion, writing $\mu$ also for
the completed measure. Write $[E]$ for the class of an event $E$ modulo null sets and
$\mathfrak B$ for the measure algebra.
The left shift $\sigma(x)_j=x_{j+1}$ acts by pullback $U[E]=[\sigma^{-1}(E)]$.

Suppose $[E]\in U^n\mathfrak B$ for every integer $n\ge 0$. The event representing
this class on coordinates $n,n+1,\ldots$ may vary with $n$. Then $E$ is independent
of every product-measurable event $B$, and also of every event in the completion:

$$
\mu(E\cap B)=\mu(E)\mu(B).
$$

The shift is **exact**: its future tail in the measure algebra is

$$
\mathfrak D_\sigma=\bigcap_{n\ge 0}U^n\mathfrak B=\{[\varnothing],[X]\}.
$$

Each tail class is null or conull. This is equality modulo null sets, not a requirement
that each representative be literally empty or all of $X$. The conclusion holds even
when some letters have probability zero or just one letter has positive probability.

## Depends on

- [Invertible observations and the future tail](invertible-observations-and-the-future-tail.md)
- [The one-sided left shift](../mixing/shift.md)
- [Product σ-algebra of a family of measurable spaces](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Product measure for an arbitrary family of probability spaces](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/infinite-pi.md)
- [Completion of a measure](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)

## Proof depends on

- [Image of the Bernoulli shift pullback on measure classes](image-of-the-bernoulli-shift-pullback-on-measure-classes.md)
- [The shift preserves the product measure](../mixing/measure-preserving-shift.md)
- [A cylinder event is independent of the far future](../mixing/measure-cylinder-inter-preimage-iterate.md)
- [Measurable cylinders form a π-system](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-form-a-pi-system.md)
- [Measurable cylinders generate the product σ-algebra](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-generate-the-product-sigma-algebra.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Measurable outer representative](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/measurable-outer-version.md)

## Expansion

Separate independence from each finite cylinder, independence from the full product
σ-algebra, and the zero–one conclusion for a class in every pullback image.

## Related results

- [Kolmogorov's zero–one law for independent σ-algebras](../../../Probability/foundations/independence-and-zero-one-laws/kolmogorov-s-zero-one-law/measure-zero-or-one-of-measurable-set-li.md), for an event itself measurable in the raw tail σ-algebra.

## Sources

Independence and exactness are derived here. External references on the prerequisite
pages are background only (not read; unverified).
