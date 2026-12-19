# Ahlswede-Katona Maximal First Zagreb Index Theorem

Among all simple graphs with $n$ vertices and $m$ edges, the sum of squared degrees, i.e. the first Zagreb index, is maximized by the quasi-star or by the quasi-complete graph with these parameters.

Fix integers $n\ge 1$ and $0\le m\le\binom{n}{2}$, and consider simple graphs $G$ on the vertex set $\lbrace 1,\dots,n\rbrace$ with exactly $m$ edges. The first Zagreb index is $M_1(G)=\sum_{v}d_G(v)^2$. The number of unordered pairs of distinct edges sharing an endpoint equals $\sum_v\binom{d_G(v)}{2}=\tfrac12\left(M_1(G)-2m\right)$, so for fixed $m$ maximizing it is the same as maximizing $M_1$.

The quasi-complete graph $QC(n,m)$ is $K_n$ if $m=\binom{n}{2}$. Otherwise let $k$ be the unique integer with $\binom{k}{2}\le m<\binom{k+1}{2}$, so that $1\le k\le n-1$, and put $t=m-\binom{k}{2}$, so $0\le t<k$; then $QC(n,m)$ has edge set

$$
\left\lbrace \lbrace i,j\rbrace : 1\le i<j\le k\right\rbrace\cup\left\lbrace \lbrace j,k+1\rbrace : 1\le j\le t\right\rbrace .
$$

The quasi-star $QS(n,m)$ is the complement of $QC\left(n,\binom{n}{2}-m\right)$. The theorem states that

$$
\max\left\lbrace M_1(G) : |V(G)|=n,\ |E(G)|=m\right\rbrace=\max\left\lbrace M_1(QC(n,m)),\,M_1(QS(n,m))\right\rbrace .
$$

## Context
The first Zagreb index arose in Huckel-type estimates of total pi-electron energy and is a basic degree-based molecular descriptor. Ahlswede and Katona reduce its extremal problem at fixed size to a comparison between two explicit graphs, and their paper further determines, as a function of $m$, which of the two is optimal.

## Depends on
None.

## Proof depends on
None.

## Expansion
First, a shifting step that replaces an edge $uw$ by $vw$ whenever $d(v)\ge d(u)$, $v\neq w$ and $vw$ is not an edge changes $M_1$ by $2(d(v)-d(u))+2>0$, so every maximizer is a threshold graph (neighborhoods nested along the degree order). Second, the complement identity $M_1(\overline{G})=n(n-1)^2-4m(n-1)+M_1(G)$ shows that maximizing $M_1$ with $m$ edges is equivalent to maximizing it with $\binom{n}{2}-m$ edges, which interchanges quasi-stars and quasi-complete graphs. Third, an exchange analysis of threshold degree sequences with fixed $n$ and $m$ shows that an optimum can be pushed to one of the two extreme threshold graphs, $QS(n,m)$ or $QC(n,m)$. Prerequisites include the shifting lemma, the threshold-graph characterization of shift-stable graphs, the complement edge and degree formulas, and the finite optimization over threshold degree sequences.

## Sources
- R. Ahlswede, G. O. H. Katona, Graphs with maximal number of adjacent pairs of edges, Acta Mathematica Academiae Scientiarum Hungaricae 32 (1978) 97-120. [doi:10.1007/BF01902206](https://doi.org/10.1007/BF01902206)
