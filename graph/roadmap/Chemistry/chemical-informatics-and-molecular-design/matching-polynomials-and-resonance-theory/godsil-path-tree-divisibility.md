# Godsil Path-Tree Theorem for Matching Polynomials

For a connected graph and a root vertex, the matching polynomial divides the characteristic polynomial of the tree of paths from that root and has the same vertex-deleted ratio, so every matching polynomial is real-rooted.

Let $G$ be a finite connected simple graph and $v\in V(G)$. The path tree $T=T(G,v)$ is the tree whose vertices are the paths of $G$ starting at $v$, that is, sequences $(w_0,w_1,\dots,w_k)$ with $k\ge 0$, $w_0=v$, pairwise distinct $w_i$, and $w_{i-1}w_i\in E(G)$ for $1\le i\le k$; two paths are adjacent in $T$ when one is obtained from the other by appending a single vertex. The root path $(v)$ is again denoted $v$. For a finite graph $H$ let $\mu(H,x)=\sum_{k\ge 0}(-1)^k m_k(H)\,x^{|V(H)|-2k}$, where $m_k(H)$ counts $k$-edge matchings and $\mu(H,x)=1$ for the graph with no vertices. Let $\phi(T,x)=\det(xI-A(T))$ and let $\rho(T)$ be the spectral radius of the adjacency matrix $A(T)$.

Theorem. As rational functions in $\mathbb{Q}(x)$ (the denominators are monic, hence nonzero, polynomials),

$$
\frac{\mu(G-v,x)}{\mu(G,x)}=\frac{\mu(T-v,x)}{\mu(T,x)}.
$$

Moreover $\mu(T,x)=\phi(T,x)$, and $\mu(G,x)$ divides $\phi(T,x)$ in $\mathbb{Z}[x]$. Consequently every root of $\mu(G,x)$ is real and lies in the closed interval $[-\rho(T),\rho(T)]$.

## Context

Real-rootedness of the matching polynomial is the Heilmann-Lieb theorem of monomer-dimer statistical mechanics, and it is what makes the acyclic reference polynomial of topological resonance energy a polynomial with real orbital-like roots. The path tree gives a combinatorial proof and an explicit spectral bound.

## Depends on

None.

## Proof depends on

None.

## Expansion

Use the vertex recursion $\mu(G,x)=x\,\mu(G-v,x)-\sum_{u\sim v}\mu(G-v-u,x)$ to write $\mu(G,x)/\mu(G-v,x)=x-\sum_{u\sim v}\mu(G-v-u,x)/\mu(G-v,x)$, and observe that $T(G,v)-v$ is the disjoint union over neighbours $u$ of $v$ of trees isomorphic to $T(G-v,u)$; induction on $|V(G)|$ (applied componentwise to $G-v$) then gives the ratio identity. For a forest every permutation term in $\det(xI-A)$ comes from a matching, so $\mu(T,x)=\phi(T,x)$. For divisibility, the identity gives $\phi(T)=\mu(G)\,\mu(T-v)/\mu(G-v)$; each component $C$ of $G-v$ contains a neighbour $u$ of $v$ by connectivity, $T(G-v,u)=T(C,u)$, and the induction hypothesis $\mu(C)\mid\mu(T(C,u))$ shows $\mu(G-v)\mid\mu(T-v)$. Real-rootedness and the bound follow from the spectral theorem for the real symmetric matrix $A(T)$. Prerequisites: the matching polynomial with its vertex recursion and multiplicativity over disjoint unions, the construction of path trees with the branch isomorphism, the forest case of the Sachs coefficient theorem, and divisibility bookkeeping for rational functions.

## Sources

- C. D. Godsil, Matchings and walks in graphs, Journal of Graph Theory 5 (1981) 285-297. [doi:10.1002/jgt.3190050310](https://doi.org/10.1002/jgt.3190050310)
