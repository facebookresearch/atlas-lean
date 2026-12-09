# Deficiency of the network G_Λ

This page concerns the reaction network $G_\Lambda$ built from a finite spanning set $\Lambda$ of the kernel of an integer matrix. It asks how the deficiency of this network depends on the size of $\Lambda$ and on the cycles of the graph of the network.

Let $A \in \mathbb{Z}^{d \times m}$. Let $\ker(A)$ be its right kernel over $\mathbb{R}$, and let $\ker_{\mathbb{Z}}(A)$ be its set of integer vectors. Let $\Lambda \subseteq \ker_{\mathbb{Z}}(A)$ be a finite set spanning $\ker(A)$, with cardinality $|\Lambda|$. Write $\gamma = \gamma^+ - \gamma^-$ with $\gamma^\pm \ge 0$ of disjoint support and let $G_\Lambda$ be the reaction network on species $X_1,\dots,X_m$ with the reversible reactions

$$\gamma^-_1 X_1 + \dots + \gamma^-_m X_m \;\rightleftharpoons\; \gamma^+_1 X_1 + \dots + \gamma^+_m X_m, \qquad \gamma \in \Lambda.$$

This is the network that underlies the mass-action system $G_{\Lambda,c}$, without its rate constants. The *complexes* of $G_\Lambda$ are the two sides of its reactions, and $V$ is the set of complexes. The *underlying undirected graph* of $G_\Lambda$ has the complexes as vertices and one edge for each reversible reaction pair. Its *cycle rank* $r$ is its number of independent cycles, and $\ell$ is its number of connected components. The *stoichiometric subspace* $S$ of $G_\Lambda$ is the span of its reaction vectors $\gamma^+ - \gamma^-$. The *deficiency* of $G_\Lambda$ is $\delta = |V| - \ell - \dim(S)$.

**Theorem.** The deficiency of $G_\Lambda$ is $|\Lambda| - r - \dim \ker(A)$ with $r$ the cycle rank of its undirected graph; it is zero when $\Lambda$ is a vector-space basis of $\ker(A)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Oskar Henriksson, Carlos Améndola, Jose Israel Rodriguez, Polly Y. Yu, "Maximum likelihood estimation of log-affine models using detailed-balanced reaction networks", *Journal of Mathematical Biology* 91(4) (2025), 34, Theorem 5.5, <https://doi.org/10.1007/s00285-025-02262-5> (preprint arXiv:2411.07986).
