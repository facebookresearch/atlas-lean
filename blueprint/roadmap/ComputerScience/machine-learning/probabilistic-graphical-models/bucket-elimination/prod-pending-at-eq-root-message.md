# On a tree network, elimination from the root agrees with variable elimination on the tree

**On a tree network, elimination from the root agrees with variable elimination on the
tree.** Let $b$ be a Bayesian network with values in a finite nonempty type on the nodes
$0, \dots, n$, in which every node $k + 1$ has exactly one parent $p(k + 1)$, and let an ordering
rank node $0$ first. For observed nodes $E$ with values $e$ and every assignment $x$, the product
at $x$ of the factors pending just before node $0$ is eliminated, starting from the table factors
and the indicator factors of $x_k = e_k$ for $k \in E$, is the root message at $x_0$ of the tree
model of $b$ with parents $p$, which by `TreeModel.rootMarginal_eq` is its unnormalized root
marginal. Source: R. Dechter, *Bucket elimination: a unifying framework for reasoning* (1999),
Section 9.1 (polytrees).
