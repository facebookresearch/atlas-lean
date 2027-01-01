# Simultaneous unboundedness for countably many operator families

Let $X$ be a real or complex Banach space. For each $m\ge1$ let $Y_m$ be a normed space over the same field and let $\mathcal T_m$ be a family of bounded linear operators from $X$ to $Y_m$ whose operator norms have no finite upper bound. Then the vectors witnessing unboundedness in **every** family form a dense $G_\delta$ subset of $X$:

$$
\{x\in X:\ \sup_{T\in\mathcal T_m}\|Tx\|=\infty\text{ for every }m\ge1\}.
$$

In particular, for sequences $(T_{m,n})_{n\ge1}$ and positive rates $r_{m,n}$, if each row has unbounded $\|T_{m,n}\|/r_{m,n}$ then a dense $G_\delta$ of vectors satisfies $\limsup_{n\to\infty}\|T_{m,n}x\|/r_{m,n}=\infty$ for every $m$. There need not be a common subsequence of indices for different rows. The countability condition is on the collection of families, not on the operators within any one family, and it cannot in general be removed.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md)
- [Countable intersections of open sets](../../../../../Topology/descriptive-set-theory/countable-intersections-of-open-sets-and-meagre/countable-intersections-of-open-sets.md)

## Proof depends on

- [For a family of bounded linear operators on a normed space with unbounded operator norms, each set where the pointwise supremum exceeds a given level is open and dense](unboundedness-sets-of-an-operator-family-are-open-and-dense.md), for the open dense sets $\{x:\sup_{T\in\mathcal T_m}\|Tx\|>k\}$.
- [Baire category theorem for completely pseudometrizable spaces](../../../../../Topology/general-topology/baire-category-theorem.md), for density of their countable intersection in the Banach space $X$.
- [A positive-infinite upper tail bound](../../../../../Order/filters/filters-at-infinity-and-ordered-limits/stable-tail-extrema/real-tail-s-sup-and-limsup-eq-top.md), for passing from an infinite supremum to an infinite $\limsup$ in the sequence form.
- [On the scalar field, two operator rows with unbounded norms can have no common subsequence of divergence, and in a Banach space of dimension at least two, uncountably many families with unbounded norms can have no common vector of unboundedness](limits-of-simultaneous-unboundedness.md), for the remarks on common subsequences and on countability.

## Expansion

- Settle the two lemma pages linked under `## Proof depends on`, then formalize the statement.
- Check the setting against Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §0.7, printed p. 39.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=51), AMS Graduate Studies in Mathematics 157 (2014), §0.7, printed p. 39, for the setting: families of bounded linear operators and the operator norms of their members.



- S. Banach and H. Steinhaus, *Sur le principe de la condensation de singularités* (1927), Théorème I, pp. 54–55, with Lemmas 1 and 3, pp. 52–53, for simultaneous divergence in the limsup sense. For arbitrary families, W. Rudin, *Real and Complex Analysis*, 3rd ed., Theorem 5.8 and proof, pp. 98–99, with the corollary to Theorem 5.6, p. 97, give the dense countable intersection.

The examples ruling out a common divergent subsequence and showing the need for a countable collection are derived here.
