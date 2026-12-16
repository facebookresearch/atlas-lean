# Bucket elimination computes the probability of the observations, for every ordering

Let
$b$ be a Bayesian network with values in a finite nonempty type, $E$ a set of nodes and $e$
values. For every ordering of the nodes and every assignment $x$, bucket elimination over
$(\mathbb{R}, +, \times)$ on the table factors of $b$ and the indicator factors of $x_k = e_k$ for
$k \in E$ gives $P(X_E = e_E)$. With $E$ the query nodes $Q$ together with the evidence nodes and
$e$ the query values on $Q$, this is $P(x_Q, e)$. Source: R. Dechter, *Bucket elimination: a
unifying framework for reasoning* (1999), Section 4.1 and Theorem 3 (p. 58).
