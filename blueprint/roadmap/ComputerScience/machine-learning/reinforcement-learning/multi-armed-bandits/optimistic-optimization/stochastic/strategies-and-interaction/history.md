# History of an interaction

Let $(\mathcal X, \mathcal A)$ be a measurable space. A *history* of length $t \ge 0$ is a sequence
$(x_1, y_1, \dots, x_t, y_t)$ of points $x_s \in \mathcal X$ and rewards $y_s \in [0, 1]$, an element of
$(\mathcal X \times [0, 1])^t$, with the product σ-algebra built from $\mathcal A$ and the Borel σ-algebra of $[0, 1]$;
the history of length $0$ is the empty sequence.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2, the spaces of past observations
  $(\mathcal X \times [0, 1])^{n-1}$.
- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 4.7
  (histories as sequences of actions and rewards). <https://tor-lattimore.com/downloads/book/book.pdf>

## Depends on

- [σ-algebra](../../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
