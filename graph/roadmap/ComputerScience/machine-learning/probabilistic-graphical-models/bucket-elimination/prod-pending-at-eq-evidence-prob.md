# Elimination from the query computes the probability of the query value and the evidence

Let $b$ be a Bayesian network with values in a finite nonempty type, $E$ a set of observed nodes
with values $e$, and $v \notin E$ a node ranked first by an ordering. For every assignment $x$,
the product at $x$ of the factors pending just before $v$ is eliminated, starting from the table
factors and the indicator factors of $x_k = e_k$ for $k \in E$, is $P(X_v = x_v, X_E = e_E)$: the
belief in $x_v$ given $e$ before normalization. Source: R. Dechter, *Bucket elimination: a
unifying framework for reasoning* (1999), Section 4.1, Fig. 17 and Theorem 3 (p. 58).
