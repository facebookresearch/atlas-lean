# The black-box first-order oracle model

In the black-box model the convex constraint set $\mathcal{X} \subseteq \mathbb{R}^d$ is known and the convex objective $f : \mathcal{X} \to \mathbb{R}$ is accessed only through oracles. A *first-order oracle* takes a point $x \in \mathcal{X}$ and returns a subgradient of $f$ at $x$; a *zeroth-order oracle* returns $f(x)$. A *black-box first-order procedure* is a map from a history $(x_1, g_1, \ldots, x_t, g_t)$, with $g_s \in \partial f(x_s)$, to the next query point $x_{t+1}$. Computation other than oracle queries is not charged: the *oracle complexity* of a class of problems is the number of queries needed to find an $\varepsilon$-approximate minimizer of every function in the class.

A subclass used for lower bounds is the span-restricted procedures, with $x_1 = 0$ and $x_{t+1} \in \mathrm{Span}(g_1, \ldots, g_t)$. The related [lower complexity bound for smooth convex minimization](exists-lower-bound-smooth-convex.md) quantifies over sequences with $x_j - x_0$ in the span of earlier gradients of a smooth function. It shifts by $x_0$ and uses gradients rather than subgradients, so recording it as an instance of this model needs a clause-by-clause comparison first.

## Depends on

- [Subdifferential of a convex function](../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Expansion

These conventions distinguish examples used in lower-bound analysis from choices that the general model must make.

- **Initial point.** The [origin-started span rule](origin-started-span-restriction.md) fixes $x_1=0$ for Bubeck’s subclass. The general model must still specify whether the start is fixed, supplied as input, or chosen by the procedure. Relating the subclass to the [smooth convex lower bound](exists-lower-bound-smooth-convex.md) requires checking the translation by the given $x_0$, the query indexing, and the use of gradients in place of subgradient replies.
- **Output.** The [best-query output correspondence](best-query-output-with-values.md) identifies the eligible outputs when objective values are available for the queries at a prescribed horizon. A best-query score does not identify an output from subgradient replies alone. The general model must still choose whether to return the last query, select a best query from the history and specify how it is identified, or use a separate output map.
- **Accuracy and termination.** For a positive integer $T$ and an attained minimum at $x^\star$, Theorem 3.14 of Bubeck scores the first $T$ queries by $\min_{1\le s\le T} f(x_s)-f(x^\star)$. A gap at most $\varepsilon>0$ meets a function-value tolerance. This score is distinct from an output rule or a stopping criterion. The general model must still specify whether accuracy is measured against the infimum or against the value at a given minimizer, how to handle a minimum that is not attained, and whether the query budget is prescribed or the procedure reports its own termination.
- **Subgradient choice.** The [least-index reply map](least-index-subgradient-oracle.md) depends only on the current query, and [its validity lemma](least-index-reply-is-subgradient.md) shows that it selects a subgradient of the max-quadratic witness. This is a fixed selector, not a history-dependent resisting oracle. The general model must still specify which subgradient choices its guarantees quantify over and whether a resisting oracle may choose replies using the history.

## Proof depends on

Definition only; no proof prerequisites.

## Sources


- Sébastien Bubeck, "Convex Optimization: Algorithms and Complexity", Foundations and Trends in Machine Learning 8(3–4), 2015, arXiv:1405.4980: Section 1.4 (black-box model, zeroth- and first-order oracles, oracle complexity) and Section 3.5 (a black-box procedure maps the history to the next query point; assumption (3.15) for the span-restricted subclass).
- Sébastien Bubeck, "Convex Optimization: Algorithms and Complexity", Foundations and Trends in Machine Learning 8(3–4), 2015, doi:10.1561/2200000050, arXiv:1405.4980v2, Section 2.1, Theorem 2.1 and the following discussion, p. 245 (function-value tolerance), and Section 3.5, Theorem 3.14, p. 282 (best-query objective gap).

