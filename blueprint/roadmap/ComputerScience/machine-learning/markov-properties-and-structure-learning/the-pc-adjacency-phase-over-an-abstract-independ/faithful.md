# Faithfulness

Let $b$ be a Bayesian network on the nodes $\{0,\ldots,n-1\}$. Let $V$ be a
finite set and $P$ a real weight on assignments from those nodes to $V$. $P$ is faithful to the
graph of $b$ if, for all pairwise disjoint sets of nodes $X$, $Y$, $Z$, $X$ is conditionally
independent of $Y$ given $Z$ in the cross-multiplied marginal sense under $P$ exactly when $X$ and
$Y$ are d-separated by $Z$ in $b$.

## Sources

- M. Kalisch and P. Bühlmann, "Estimating high-dimensional directed acyclic graphs with the PC-algorithm", *Journal of Machine Learning Research* 8 (2007), §2.1, for faithfulness of a probability distribution, stated there for pairs of nodes.
