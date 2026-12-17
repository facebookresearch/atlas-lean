# Fixed tags in the weak closure of the correspondence graph

Let $\Delta=((v_i,w_i))_{i=1}^r$ be a relaxed Post correspondence instance whose component words are nonempty and satisfy $v_i\ne w_i$ for every $1\le i\le r$. In the weak closure $L^w(G_\Delta)$ of its four-process graph, there is an MSC in which every message from $P_1$ to $P_2$ has a label of the form $(i,1)$ for some $1\le i\le r$ and every message from $P_4$ to $P_3$ has a label of the form $(i,0)$ for some $1\le i\le r$, if and only if there are an integer $m\ge 1$ and indices $i_1,\ldots,i_m$ with $1\le i_j\le r$ for every $1\le j\le m$ such that $v_{i_1}\cdots v_{i_m}=w_{i_1}\cdots w_{i_m}$ and $w_{i_1}\cdots w_{i_j}$ is a prefix of $v_{i_1}\cdots v_{i_j}$ for every $1\le j\le m$. These are the relaxed-solution conditions with longer-side choices $x_j=v_{i_j}$ and prefix-side choices $y_j=w_{i_j}$. Any such MSC lies outside $L(G_\Delta)$: an accepting path uses at least one chart vertex, and the two tags on each chart vertex have the same bit.

## Depends on

- [MSC graphs](msc-graphs.md)
- [Weak closure and weak realizability of sets of MSCs](weak-closure-and-weak-realizability.md)
- [Relaxed Post correspondence](relaxed-post-correspondence.md)
- [The four-process MSC graph for relaxed Post correspondence](relaxed-post-correspondence-msc-graph.md)

## Proof depends on

None.

## Sources

- Rajeev Alur, Kousha Etessami and Mihalis Yannakakis, "Realizability and verification of MSC graphs", Theoretical Computer Science 331(1):97–114 (2005), doi:10.1016/j.tcs.2004.09.034; authors' manuscript, Section 3.1, Claim 1 in the proof of Theorem 1, pp. 11–12, and Section 4.2, proof of Theorem 9, p. 20.
