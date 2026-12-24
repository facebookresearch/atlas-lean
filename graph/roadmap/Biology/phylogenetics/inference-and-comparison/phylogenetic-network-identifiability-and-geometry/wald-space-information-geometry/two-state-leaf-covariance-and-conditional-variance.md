# Leaf covariance and conditional variance for the two-state symmetric process

Let $T$ be a phylogenetic tree with edge lengths and $\ell_{t_1 t_2}$ the [path length](../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/weighted-distance/weighted-dist.md) between points $t_1, t_2$ of $T$. The tree is finite and unrooted, with $N \ge 2$ bijectively labelled leaves (the degree-one vertices) and no degree-two vertices. Lengths are nonnegative and positive on edges incident to leaves. Marking $t_1,t_2$ in edge interiors subdivides those edges into positive-length segments; only the marks can then have degree two. The two points may coincide.

The two-state symmetric Markov process assigns $X(t) \in \{0, 1\}$ to each point, is stationary with $X(t) \sim \mathrm{Bern}(1/2)$, and has

$$\Pr\bigl(X(t_2) = X(t_1)\bigr) = \tfrac{1}{2}\bigl(1 + e^{-\ell_{t_1 t_2}}\bigr), \qquad \Pr\bigl(X(t_2) \ne X(t_1)\bigr) = \tfrac{1}{2}\bigl(1 - e^{-\ell_{t_1 t_2}}\bigr).$$

On the marked tree this means a probability law on binary assignments with the [Markov property](../../../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/markov-random-fields-gibbs-factorization-and-the/global-markov.md) (separated sets of vertices are conditionally independent given the separating vertices), these marginals and the displayed probabilities for every pair of vertices.

Then for leaves $u, v$ with values $X_u, X_v$, including $u = v$,

$$\operatorname{Cov}(X_u, X_v) = \tfrac{1}{4} e^{-\ell_{uv}},$$

and the conditional law of $X(t_2)$ given $X(t_1) = \omega \in \{0, 1\}$ has variance $\tfrac{1}{4}\bigl(1 - e^{-2\ell_{t_1 t_2}}\bigr)$.

## Sources

- M. K. Garba et al., *Information geometry for phylogenetic trees*, J. Math. Biol. 82 (2021), 19. [PMC7884381](https://pmc.ncbi.nlm.nih.gov/articles/PMC7884381/), Sections 2.1 and 2.3, Equation (2.1) and Lemma 2.1.
