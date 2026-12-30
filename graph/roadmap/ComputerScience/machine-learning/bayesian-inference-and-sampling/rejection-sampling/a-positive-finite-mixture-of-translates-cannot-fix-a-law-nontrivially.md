# A positive finite mixture of translates cannot fix a law nontrivially

Let $\mu$ be a Borel probability measure on $\mathbb R$. For $a\in\mathbb R$, write $\tau_a\mu$ for its push-forward under $x\mapsto x+a$.
For a finite index set $I$, take real shifts $a_i$ and nonnegative real weights $w_i$. Put $W=\sum_{i\in I}w_i$.

Then the following equivalence holds, with equality of finite measures on the left:

$$
\sum_{i\in I}w_i\,\tau_{a_i}\mu=W\mu
\quad\Longleftrightarrow\quad
a_i=0\text{ for every }i\in I\text{ with }w_i>0.
$$

No moment assumption on $\mu$ is needed. If $W=0$, including when $I$ is empty, both measures vanish and no shift is constrained.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Characteristic function of a measure](../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Affine transformation of a characteristic function](../../../../Probability/central-limit-theorems/de-moivre-laplace-theorem/char-fun-map-affine.md)
- [The characteristic function is additive in the measure](../../../../MeasureTheory/measures/signed-measure-fourier-uniqueness/char-fun-add.md)
- [Complex exponential in real coordinates](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Fibres of the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/fibres-of-the-complex-exponential.md)

## Sources

The mixture criterion is derived here. The credit to *Law of a random element* concerns only the push-forward convention (not read; unverified).
