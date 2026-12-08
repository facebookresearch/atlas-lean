# The mean-degree friendship paradox

Let $G=(W,E)$ be a finite undirected simple graph with at least one edge. Write $d_v$ for the degree of $v\in W$ and $n=|W|$. Let $V$ be sampled by choosing a uniform unoriented edge and then a fair endpoint, and let $U$ be a uniform vertex of $W$, including any isolates. Then

$$
\mathbb{E}[d_V]=\frac{\sum_{v\in W} d_v^2}{\sum_{v\in W}d_v}
\;\geq\; \frac{\sum_{v\in W}d_v}{n}=\mathbb{E}[d_U],
$$

with equality if and only if all vertices have the same degree.

## Proof

The degree-biased endpoint law gives the ratio by summing $d_v\Pr(V=v)$. Write $X=d_U$ and $\mu=\mathbb{E}[X]$. There is at least one edge, so $n>0$ and $\mu=2|E|/n>0$. Dividing both sums in the ratio by $n$ gives $\mathbb{E}[X^2]/\mu$, hence

$$
\mathbb{E}[d_V]-\mu
=\frac{\mathbb{E}[X^2]-\mu^2}{\mu}
=\frac{\operatorname{Var}(X)}{\mu}\geq 0.
$$

Each vertex has positive probability under $U$, so the variance vanishes exactly when the degree is constant on $W$.

## Remarks

This is a comparison of two population means, not a comparison at every vertex. Sampling an edge end weights vertices in proportion to degree. By contrast, first selecting a uniform vertex and then a uniform neighbor of that vertex gives equal weight to each vertex's own neighbor average. These are different averages: the second procedure is not even defined at an isolated starting vertex without an additional convention. Isolates contribute zero to the sum defining the whole-graph mean but still count in its denominator $n$.

On a three-vertex path the degrees are $1,2,1$. The uniform-vertex mean is $4/3$, the uniform-edge-end mean is $3/2$, and the uniform-vertex mean of the three neighbor averages $2,1,2$ is $5/3$. The middle vertex has degree $2$, greater than the mean degree $1$ of its own neighbors.

## Depends on

- [Degree bias at a uniform edge end](degree-bias-at-a-uniform-edge-end.md)

## Proof depends on

None.

## Sources

- Scott L. Feld, [“Why Your Friends Have More Friends Than You Do”](https://doi.org/10.1086/229693), *American Journal of Sociology* 96(6) (1991), 1464–1477, p. 1470, “Variance Affects the Mean Number of Friends of Friends” and footnote 4 (variance identity), and pp. 1470–1471, “The Arrangement of Individual Friends” (per-friend versus per-person averages).
