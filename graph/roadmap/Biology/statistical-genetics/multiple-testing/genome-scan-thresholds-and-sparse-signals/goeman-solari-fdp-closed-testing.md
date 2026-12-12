# Goeman-Solari simultaneous FDP bounds by closed testing

Closed testing with any valid local tests gives, simultaneously for every subset of hypotheses, an upper confidence bound on its number of false discoveries, permitting post hoc selection of the subset.

Let $\mathcal{H}$ be a finite family of hypotheses with true nulls $T\subseteq\mathcal{H}$, let each nonempty intersection $H_I$, $I\subseteq\mathcal{H}$, have a valid level-$\alpha$ local test, let $\mathcal{X}$ be the collection of nonempty $I$ rejected by the closed testing procedure (all nonempty supersets of $I$ rejected locally), and by convention $\emptyset\notin\mathcal{X}$.

**Theorem (Goeman and Solari, 2011).** Under the hypotheses above, defining for each $R\subseteq\mathcal{H}$

$$
t_\alpha(R)=\max\{|I|:\ I\subseteq R,\ I\notin\mathcal{X}\}\ \ (\ge0),\qquad \Pr\bigl(|R\cap T|\le t_\alpha(R)\ \text{for all}\ R\subseteq\mathcal{H}\bigr)\ge1-\alpha,
$$

so the bounds hold simultaneously over all sets, including sets chosen after seeing the data; with probability at least $1-\alpha$ every $R$ contains at least $|R|-t_\alpha(R)$ false null hypotheses, that is, true discoveries.

## Depends on

None.

## Proof depends on

- [The closed testing principle](../../../../Probability/hypothesis-testing/closed-testing-principle/measure-closed-familywise-error-le.md)
- [The Bonferroni procedure controls the FWER](../../../../Probability/hypothesis-testing/bonferroni-correction/measure-bonferroni-familywise-error-le.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Closed testing principle.
2. Construction of the false-discovery bound for each set.
3. Simultaneity and post hoc validity.

## Sources

- [J. J. Goeman and A. Solari, *Multiple testing for exploratory research*, Statistical Science 26 (2011), 584-597](https://doi.org/10.1214/11-STS356)
