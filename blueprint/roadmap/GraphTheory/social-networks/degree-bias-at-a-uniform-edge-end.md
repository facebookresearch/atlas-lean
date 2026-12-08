# Degree bias at a uniform edge end

Let $G=(W,E)$ be a finite undirected simple graph with at least one edge, and write $d_v$ for the degree of $v\in W$. Choose an unoriented edge uniformly and then choose one of its two endpoints with probability $1/2$ each. If $V$ is the selected vertex, then for every $v\in W$,

$$
\Pr(V=v)=\frac{d_v}{\sum_{w\in W}d_w}.
$$

## Proof

Choosing the edge and its endpoint is equivalent to choosing a uniform oriented edge and taking its head. There are $2|E|$ such oriented edges, and exactly $d_v$ have head $v$, one for each edge incident with $v$. Counting the oriented edges by their heads gives $\sum_{w\in W}d_w=2|E|>0$. In particular, an isolated vertex has probability zero of being selected.

## Depends on

None.

## Proof depends on

None.

## Sources

- Scott L. Feld, [“Why Your Friends Have More Friends Than You Do”](https://doi.org/10.1086/229693), *American Journal of Sociology* 96(6) (1991), 1464–1477, p. 1470, “Variance Affects the Mean Number of Friends of Friends,” especially footnote 4 (each vertex occurs once per incident friendship).
- M. E. J. Newman, S. H. Strogatz and D. J. Watts, "Random graphs with arbitrary degree distributions and their applications", Phys. Rev. E 64 (2001) 026118, §II A (author's copy arXiv:cond-mat/0007235): “Another quantity that will be important to us is the distribution of the degree of the vertices that we arrive at by following a randomly chosen edge. Such an edge arrives at a vertex with probability proportional to the degree of that vertex, and the vertex therefore has a probability distribution of degree proportional to $kp_{k}$.”
