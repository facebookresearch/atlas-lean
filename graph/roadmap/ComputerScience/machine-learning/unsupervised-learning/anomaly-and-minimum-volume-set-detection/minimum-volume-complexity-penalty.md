# Distribution-free complexity penalty for a class of sets

Let $\mathcal G$ be a class of measurable subsets of a measurable space $\mathcal X\subseteq\mathbb R^d$. For a sample $S=(X_1,\ldots,X_n)$ of size $n\ge1$, put $\widehat P_S(G)=\#\{i:X_i\in G\}/n$.

A function $\phi(G,S,\delta)$ is a distribution-free complexity penalty for $\mathcal G$ if, for every probability law $P$ on $\mathcal X$ and every $0<\delta<1$,

$$
P^n\!\left\{S:\exists G\in\mathcal G,\quad
 |P(G)-\widehat P_S(G)|>\phi(G,S,\delta)\right\}\le\delta.
$$

Here $P^n$ is the law of $n$ independent draws from $P$ on the product σ-algebra. The deviation event is simultaneous over the class and is taken to be measurable.

## Depends on

- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Empirical measure of a sample](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)

## Proof depends on

None.

## Sources

- C. D. Scott and R. D. Nowak, [*Learning Minimum Volume Sets*](https://jmlr.org/papers/volume7/scott06a/scott06a.pdf), Journal of Machine Learning Research 7 (2006), §1.3, p. 668, and §2, Definition 2, p. 669.
