# Kesselheim–Radke–Tönnis–Vöcking: optimal $1/e$-competitive weighted bipartite matching in random order

Kesselheim, Radke, Tönnis and Vöcking showed that for edge-weighted bipartite matching with online vertices arriving in uniformly random order, sampling a $1/e$ fraction and then following optimal matchings of the revealed graph gives expected weight at least $(1/e - 1/n)$ times the optimum.

**Theorem (Kesselheim–Radke–Tönnis–Vöcking, 2013).** Let $G = (L \cup R, E)$ be a bipartite graph with nonnegative edge weights, where the offline vertices $R$ and the number $n = |L| \ge 1$ of online vertices are known in advance, and the vertices of $L$ arrive in uniformly random order, each revealing its incident edges and their weights; on arrival a vertex must be matched irrevocably to an unmatched neighbour or left unmatched. Fix a deterministic rule that maps every subset $L' \subseteq L$ to a maximum-weight matching $M(L')$ of the subgraph induced by $L' \cup R$, depending only on the set $L'$ (not on the order in which its vertices arrived). The algorithm rejects the first $\lfloor n/e \rfloor$ arrivals; when the $\ell$-th vertex $v$ arrives with $\ell \gt \lfloor n/e \rfloor$, it computes $M^{(\ell)} = M(\{\text{first } \ell \text{ arrivals}\})$ and matches $v$ to its partner in $M^{(\ell)}$ if $v$ is matched there and that partner is still free. Then

$$
\mathbb{E}\bigl[w(\mathrm{ALG})\bigr] \ge \Bigl(\frac{1}{e} - \frac{1}{n}\Bigr) \mathrm{OPT},
$$

where $\mathrm{OPT}$ is the maximum weight of a matching of $G$.

## Expansion

For $n\le2$ the claimed lower bound is nonpositive; take $n\ge3$. Use a maximum matching determined solely by the subset, giving a missing proposal weight zero. Let $S_\ell$ be the set of the first $\ell$ arrivals, a uniformly random $\ell$-subset of $L$, and $v$ the $\ell$-th arrival, uniform in $S_\ell$ given $S_\ell$. *Weight of the proposed edge.* Restricting a maximum matching of $G$ to $S_\ell$ shows $\mathbb{E}[w(M(S_\ell))] \ge (\ell/n)\,\mathrm{OPT}$, so the edge $e^{(\ell)}$ of $v$ in $M^{(\ell)}$ has $\mathbb{E}[w(e^{(\ell)})] \ge \mathrm{OPT}/n$. *Availability of the partner, by backward exposure.* Condition on $S_\ell$ and $v$; the order of the first $\ell - 1$ arrivals is then uniform. The partner $u$ can have been taken only at a step $k$ with $\lfloor n/e \rfloor \lt k \lt \ell$ in which the $k$-th arrival is $u$'s partner in $M(S_k)$. Exposing the order backwards from $k = \ell - 1$ down, given $S_k$ the $k$-th arrival is uniform in $S_k$ and $M(S_k)$ is determined by the set $S_k$ alone, so this event has conditional probability at most $1/k$, whatever was exposed at later steps. Hence $\Pr[u \text{ free} \mid S_\ell, v] \ge \prod_{k = \lfloor n/e \rfloor + 1}^{\ell - 1}(1 - 1/k) = \lfloor n/e \rfloor/(\ell - 1)$. Because $w(e^{(\ell)})$ is determined by $(S_\ell, v)$, the expected gain at step $\ell$ is at least $\frac{\lfloor n/e \rfloor}{\ell - 1} \cdot \frac{\mathrm{OPT}}{n}$. Summing over $\ell = \lfloor n/e \rfloor + 1, \dots, n$ and estimating the harmonic sum gives $(1/e - 1/n)\,\mathrm{OPT}$ (for $n \le 2$, $\lfloor n/e \rfloor = 0$ and the right-hand side is nonpositive). The source notes that the ratio $1/e$ matches the classical secretary problem, the special case $|R| = 1$.

Key unstated prerequisites needed before this node is ready for formalization:

- The random-order model with known $n$, and the fact that a random prefix is a uniformly random subset with its last element uniform in it.
- Maximum-weight bipartite matching and a deterministic tie-breaking rule depending only on the vertex set.
- The backward-exposure argument giving $\Pr[u \text{ free}] \ge \lfloor n/e \rfloor/(\ell-1)$, conditional on the revealed set and the current vertex.
- The estimate $\frac{\lfloor n/e \rfloor}{n}\sum_{j = \lfloor n/e \rfloor}^{n-1} \frac{1}{j} \ge \frac{1}{e} - \frac{1}{n}$ for $n \ge 3$.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Kesselheim, K. Radke, A. Tönnis and B. Vöcking, “An Optimal Online Algorithm for Weighted Bipartite Matching and Extensions to Combinatorial Auctions”, *Algorithms – ESA 2013, Lecture Notes in Computer Science* 8125 (2013), 589–600, [doi:10.1007/978-3-642-40450-4_50](https://doi.org/10.1007/978-3-642-40450-4_50) (Section 2 on edge-weighted bipartite matching: the algorithm, Lemma 1 and the main theorem $\mathbb{E}[w(M)] \ge (1/e - 1/n)\,\mathrm{OPT}$, numbered as in the authors' version).
