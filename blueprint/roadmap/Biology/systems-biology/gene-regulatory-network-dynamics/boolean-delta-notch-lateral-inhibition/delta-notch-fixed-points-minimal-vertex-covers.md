# Delta–Notch fixed points: minimal vertex covers

This page is about the stable states of the Boolean Delta–Notch model of lateral inhibition on a graph of cells. In this model, Delta in neighbouring cells activates Notch, and Notch inhibits Delta in its own cell. The page asks which states the asynchronous dynamics leaves unchanged.

Let $\mathcal G$ be a finite undirected graph on the cells $C=\{1,\dots,L\}$ and let $\mathcal S(i)$ be the neighbours of $i$. Here $\mathbb B=\{0,1\}$, and $\vee$ and $\wedge$ are Boolean OR and AND. $\bar n$ is the componentwise negation of $n$, so $\bar n_i=1-n_i$.

The **Boolean Delta–Notch system** $F:\mathbb B^{2L}\to\mathbb B^{2L}$ on states $(n,d)$ (Notch and Delta levels) is

$$F_i(n,d)=\bigvee_{j\in\mathcal S(i)}d_j,\qquad F_{i+L}(n,d)=\bar n_i\qquad(i\in C),$$

updated asynchronously (one component at a time). Eliminating the Delta variables gives the reduced OR–NOT network $N:\mathbb B^L\to\mathbb B^L$,

$$N_i(n)=\bigvee_{j\in\mathcal S(i)}\bar n_j=\overline{\textstyle\bigwedge_{j\in\mathcal S(i)}n_j}.$$

A fixed point of $F$ is a state $x$ with $F(x)=x$. A vertex cover of $\mathcal G$ is a set $Q\subseteq C$ such that every edge of $\mathcal G$ has an endpoint in $Q$. It is minimal (with respect to inclusion) when no proper subset of $Q$ is a vertex cover. An independent set is a set of cells in which no two cells are neighbours.

**Theorem.** The fixed points of $F$ are the states $(n,\bar n)$ for which $\{i: n_i=1\}$ is a minimal (with respect to inclusion) vertex cover of $\mathcal G$. So the stable patterns alternate primary-fate cells (high Delta, low Notch: the complement of the cover, an independent set) and secondary-fate cells.

## Expansion

A fixed point of $N$ satisfies $n_i=1$ exactly when some neighbour has $n_j=0$. Then $U=\{i:n_i=1\}$ covers every edge (if $n_i=n_j=0$ for an edge $ij$, $n_i$ would have to be $1$), and every $i\in U$ has a neighbour outside $U$, so removing $i$ uncovers an edge: $U$ is a minimal cover; conversely a minimal cover gives a fixed point. The elimination lemma ([Elimination lemma for Boolean networks](elimination-lemma-for-boolean-networks.md)) transfers this to $F$ because no variable regulates itself; the Delta coordinates are then determined as $d=\bar n$.

## Sources

- E. Tonello and H. Siebert, "Boolean analysis of lateral inhibition", Journal of Mathematical Biology 81(2) (2020) 463–486, <https://doi.org/10.1007/s00285-020-01515-9>, PMCID PMC7427764. Section 3, Theorem 3.1.
