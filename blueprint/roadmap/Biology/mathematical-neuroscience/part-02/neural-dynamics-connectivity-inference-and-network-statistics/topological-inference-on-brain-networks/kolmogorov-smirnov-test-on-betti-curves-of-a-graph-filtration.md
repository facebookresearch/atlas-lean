# Kolmogorov–Smirnov distance between Betti curves of two graph filtrations

Let $\mathcal X^1=(V,w^1)$ and $\mathcal X^2=(V,w^2)$ be weighted complete graphs on the same set $V$ of $p\ge1$ nodes, each with pairwise distinct positive weights, and let $\mathcal X^1_\epsilon$ and $\mathcal X^2_\epsilon$ be their binary networks, as in the [graph filtration](graph-filtration-of-a-weighted-complete-graph.md). For $j\in\{0,1\}$, the **Kolmogorov–Smirnov distance** between their $\beta_j$ curves is

$$
D_{KS}(\mathcal X^1,\mathcal X^2)=\sup_{\epsilon\ge0}\bigl|\beta_j(\mathcal X^1_\epsilon)-\beta_j(\mathcal X^2_\epsilon)\bigr| .
$$

Let $W$ be the finite set consisting of $0$ and all edge weights of $\mathcal X^1$ and of $\mathcal X^2$. Then

$$
D_{KS}(\mathcal X^1,\mathcal X^2)=\max_{t\in W}\bigl|\beta_j(\mathcal X^1_t)-\beta_j(\mathcal X^2_t)\bigr| ,
$$

so the supremum is attained.

## Depends on

- [Graph filtration of a weighted complete graph](graph-filtration-of-a-weighted-complete-graph.md)

## Proof depends on

None.

## Remarks

Both sources go further and assign probabilities to a discretized distance. For $q\ge1$ common filtration values $\epsilon_1<\dots<\epsilon_q$ they put

$$
D_q=\max_{1\le i\le q}\bigl|\beta_j(\mathcal X^1_{\epsilon_i})-\beta_j(\mathcal X^2_{\epsilon_i})\bigr| .
$$

Chung et al. (2019, Theorem 3, whose proof they refer to the 2017 paper) state, for $d>0$,

$$
\mathbb P(D_q\ge d)=1-\frac{A_{q,q}}{\binom{2q}{q}} ,
$$

where $A_{u,v}$ counts the monotone lattice paths from $(0,0)$ to $(u,v)$ that stay in the band $|u-v|<d$. In their Eq. (4) they state, for $d>0$, the limit

$$
\lim_{q\to\infty}\mathbb P\bigl(D_q/\sqrt{2q}\ge d\bigr)=2\sum_{i=1}^{\infty}(-1)^{i-1}e^{-2i^2d^2},
$$

from which they compute an asymptotic p-value. Chung et al. (2017, Section 4, Theorems 2 and 3) obtain the same count for monotone features of their graph filtrations. Their null assumption is that, once the $2q$ values of the two feature curves at the grid points are pooled and sorted, every arrangement of the two labels is equally likely. They state the limit without proof, referring to classical results.

The count concerns a uniformly random lattice walk whose steps record the rank order of the pooled, sorted feature values. $D_q$ is a vertical difference: it compares the two curves at the same filtration value. Applying the count to $D_q$ therefore needs two further assumptions that the deterministic setting of this page does not supply: that $D_q$ equals the largest deviation $|u-v|$ of the walk, and a probability model under which all walks are equally likely. Without them, neither the distribution nor the asymptotic p-value follows for the distance defined here. The Expansion gives a small case in which the count does not describe $D_q$.

## Expansion

This is a derived proof, not part of the statement. By the [graph filtration](graph-filtration-of-a-weighted-complete-graph.md), each $\mathcal X^i_\epsilon$ is constant on every interval $[w^i_{(k)},w^i_{(k+1)})$ between consecutive levels of its own filtration and on $[w^i_{(m)},\infty)$, where $m=p(p-1)/2$ is the number of edges of each graph and $w^i_{(m)}$ is its last filtration level (zero if $m=0$). List $W$ as $t_0=0<t_1<\dots<t_r$. Every level of either filtration lies in $W$, so on each interval $[t_{s-1},t_s)$ and on $[t_r,\infty)$ both graphs, and hence both Betti curves, are constant. The supremum over $\epsilon\ge0$ is therefore the maximum over $W$.

Each curve alone is determined by its own $m+1$ levels, but the comparison needs the levels of both graphs. Both sources state the identity for a grid of “all the sorted edge weights”. Using only one graph’s weights can miss the supremum: for three nodes with weights $3,4,5$ in $\mathcal X^1$ and $2,6,7$ in $\mathcal X^2$, the $\beta_1$ curves differ by one on $[2,3)$, but they agree at $0$ and at each weight of $\mathcal X^1$.

*A small case for the remarks (derived, not from the sources).* Take $p=2$, so each graph has a single edge, with weights $w^1,w^2>0$. Then $\beta_1\equiv0$, and $\beta_0(\mathcal X^i_\epsilon)$ is $1$ for $\epsilon<w^i$ and $2$ for $\epsilon\ge w^i$. Hence $|\beta_0(\mathcal X^1_\epsilon)-\beta_0(\mathcal X^2_\epsilon)|\le1$ for every $\epsilon$, and $D_q\le1$ for every $q\ge1$, every choice of $q$ common filtration values and every choice of weights, including two independent draws from one continuous law. In particular, sampling the two one-edge graphs at $q=2$ common filtration values $\epsilon_1<\epsilon_2$ gives $D_2\le1$, while the lattice-path count with $q=2$ and $d=2$ gives $\mathbb P(D_2\ge2)=1-4/6=1/3$. This is the probability $2/\binom42$ that a uniform walk with two steps of each kind takes both steps of one kind first, the case $\mathbb P(D_q\ge q)=2/\binom{2q}{q}$ listed after Theorem 2 of the 2017 paper. So the count is not the law of $D_2$ in this class: its $q$ is the number of sampled filtration values, while each curve here has a single jump. More generally, for a fixed node set $1\le\beta_0\le p$ and $0\le\beta_1\le(p-1)(p-2)/2$, so $D_q/\sqrt{2q}\to0$ as $q\to\infty$, whatever the $q$ sampled values, and refining the grid alone cannot produce the nondegenerate limit of Eq. (4). This concerns only a fixed node set and the filtrations of this page; it says nothing about limits in which the number of nodes grows or about other filtration models.

## Sources

- M. K. Chung, H. Lee, A. DiChristofano, H. Ombao and V. Solo, “Exact topological inference of the resting-state brain networks in twins”, *Network Neuroscience* 3(3) (2019), 674–694, <https://doi.org/10.1162/netn_a_00091> (PMC6663192): section “Kolmogorov–Smirnov distance”, the definitions of $D_{KS}$ and its discretization $D_q$, the identity $D_{KS}=D_q$ when the filtration values run through all the sorted edge weights, Theorem 3 and Eq. (4); section “Graph filtration”, Definition 1.
- M. K. Chung, V. Vilalta-Gil, H. Lee, P. J. Rathouz, B. B. Lahey and D. H. Zald, “Exact topological inference for paired brain networks via persistent homology”, *Information Processing in Medical Imaging* (IPMI 2017), Lecture Notes in Computer Science 10265, 299–310, <https://doi.org/10.1007/978-3-319-59050-9_24> (author manuscript PMC5654491): Section 3, “Distance between networks”, the distance between two graph filtrations, its discretization $D_q$ and the same identity, for filtrations indexed by $[0,1]$; Section 4, “Exact topological inference”, the null hypothesis, Theorem 2 with its proof and the special cases listed after it, and Theorem 3.
