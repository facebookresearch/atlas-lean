# Fibonacci Kekule Count of Fibonacenes

Every fibonacene, an unbranched catacondensed chain of $h$ hexagons in which every internal hexagon is angularly annelated, has exactly $F_{h+2}$ Kekule structures, where $F_1=F_2=1$.

A hexagonal chain with $h\ge 1$ hexagons is a graph $G_h$ built recursively: $G_1$ is a $6$-cycle $H_1$, and for $k\ge 2$ the graph $G_k$ is obtained from $G_{k-1}$ by gluing a new $6$-cycle $H_k$ along one edge $e_k$ of $H_{k-1}$, the other four vertices of $H_k$ being new, where for $k\ge 3$ the edge $e_k$ is required to share no vertex with $e_{k-1}$. For $2\le k\le h-1$ the hexagon $H_k$ contains the two vertex-disjoint edges $e_k$ and $e_{k+1}$; it is linearly annelated if they are opposite edges of $H_k$ and angularly annelated otherwise (then exactly one edge of $H_k$ lies between them on one side). A fibonacene is a hexagonal chain in which every internal hexagon $H_2,\dots,H_{h-1}$ is angularly annelated. Let $K(G)$ be the number of perfect matchings of $G$ and let $F_1=F_2=1$, $F_{k+1}=F_k+F_{k-1}$.

Theorem. For every $h\ge 1$ and every fibonacene $G_h$ with $h$ hexagons,

$$
K(G_h)=F_{h+2}.
$$

In particular all fibonacenes with the same number of hexagons have the same number of Kekule structures, regardless of the left or right turns taken at each angular hexagon.

## Context

Fibonacenes include zigzag chains such as phenacenes such as phenanthrene, chrysene and picene and the helicenes, and they sit at the opposite extreme from the linear acenes, which have only $h+1$ Kekule structures. Their Fibonacci counts make them the standard example of how annelation geometry controls resonance stabilization.

## Depends on

None.

## Proof depends on

None.

## Expansion

Condition on the terminal hexagon $H_h$, attached along $e_h=xy$: the edges of $H_h$ other than $e_h$ form a path $x,p,q,r,s,y$, and in a perfect matching either $xp,qr,sy$ are used (and the rest is a perfect matching of $G_{h-1}-x-y$) or $pq,rs$ are used (and the rest is a perfect matching of $G_{h-1}$). Hence $K(G_h)=K(G_{h-1})+K(G_{h-1}-x-y)$, and because $H_{h-1}$ is angularly annelated, removing $x,y$ forces the bonds of $H_{h-1}$ so that $K(G_{h-1}-x-y)=K(G_{h-2})$, with the convention that $G_0$ is a single edge, $K(G_0)=1$. With $K(G_1)=2=F_3$ and $K(G_0)=1=F_2$ the recursion $K(G_h)=K(G_{h-1})+K(G_{h-2})$ gives $K(G_h)=F_{h+2}$. Prerequisites: hexagonal chains as abstract graphs with annelation types, the terminal-hexagon decomposition of perfect matchings, the forced-bond lemma at an angular hexagon, and Fibonacci induction.

## Sources

- I. Gutman, S. Klavzar, Chemical graph theory of fibonacenes, MATCH Communications in Mathematical and in Computer Chemistry 55 (2006) 39-54. [MATCH article PDF](https://match.pmf.kg.ac.rs/electronic_versions/Match55/n1/match55n1_39-54.pdf)
