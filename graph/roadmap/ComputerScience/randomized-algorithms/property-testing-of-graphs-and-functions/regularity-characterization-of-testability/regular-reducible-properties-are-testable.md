# Regular-reducible graph properties are testable

Every regular-reducible graph property is testable with two-sided error and a number of queries depending only on the proximity parameter, as on the linked testability page.

## Proof sketch

Let $\mathcal P$ be regular-reducible and let $\varepsilon > 0$ and $n$ be given. Take $\delta = \varepsilon/4$, $r = r_{\mathcal P}(\varepsilon/4)$ and the family $\mathcal R_n$ of at most $r$ instances of complexity at most $r$. Each property "satisfying $R$" is testable, so by distance estimation there is, for each $R \in \mathcal R_n$, an algorithm that tells graphs $\varepsilon/4$-close to satisfying $R$ from graphs $3\varepsilon/4$-far from satisfying it; repeating it and taking the majority vote raises its success probability to $1 - 1/(3r)$ at a cost depending only on $\varepsilon$. The tester runs this for every $R \in \mathcal R_n$ and accepts exactly when some run reports "close". By the union bound, with probability at least $2/3$ no run errs. A graph in $\mathcal P$ is $\varepsilon/4$-close to satisfying some $R \in \mathcal R_n$ and is then accepted; a graph $\varepsilon$-far from $\mathcal P$ is $3\varepsilon/4$-far from satisfying every $R \in \mathcal R_n$ and is then rejected. The source bounds the number of queries by a function of $\varepsilon$ alone, since the number $r$ of instances and their complexities are bounded in terms of $\varepsilon$.

## Expansion

The source's proof bounds the number of queries of this tester by a function of $\varepsilon$ alone, from the bounds on the number $r$ of instances in $\mathcal R_n$ and on their complexity. Since $\mathcal R_n$ changes with $n$, this needs the query bounds of the testers for the instances (the linked page on testing a regularity instance, whose bound depends on $\varepsilon$ and on the order and error parameter of the instance) and of the close-or-far algorithms built from them (the linked distance-estimation page) to hold uniformly over all regularity instances of complexity at most $r$; the source states the resulting bound without this argument. Expanding this node means stating such uniform bounds, from a settling source or with a proof, and checking the proof sketch above against them.

## Depends on

- [Regular-reducible graph properties](regular-reducible-graph-property.md): the hypothesis.
- [Testable graph properties (two-sided error)](testable-graph-property.md): the conclusion.

## Proof depends on

- [Satisfying a regularity instance is testable](satisfying-a-regularity-instance-is-testable.md): each instance of the family is testable.
- [Testable graph properties have constant-query distance estimation](testable-properties-admit-distance-estimation.md): telling close from far for each instance.
- [Majority-vote amplification at any advantage](../../../../Probability/concentration-inequalities/majority-vote-amplification/majority-vote-amplification-at-any-advantage.md): the majority vote over repetitions.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: the proof of Theorem 2 in Section 6, second direction (from regular-reducible to testable), with Definition 2.6, Theorem 1 and Theorem 3. The source writes the repetition as a majority vote without naming a bound for it.
