# Skeleton theorem under faithfulness

For a Bayesian network $b$ and a real-valued function $P$ on
assignments with values in a finite set that is faithful to the graph of $b$ (Kalisch and Bühlmann assume $P$ is a probability distribution with $P \ge 0$ and $\sum_x P(x) = 1$; the statement without those normalization hypotheses is derived here), the adjacency phase of the PC algorithm run with the population oracle of $P$ returns the
skeleton of $b$.

## Sources

- M. Kalisch and P. Bühlmann, "Estimating high-dimensional directed acyclic graphs with the PC-algorithm", *Journal of Machine Learning Research* 8 (2007), §2.2.1, Proposition 1, for the skeleton that their population algorithm (Algorithm 1) returns under faithfulness; the adjacency phase here runs a fixed schedule of rounds.
