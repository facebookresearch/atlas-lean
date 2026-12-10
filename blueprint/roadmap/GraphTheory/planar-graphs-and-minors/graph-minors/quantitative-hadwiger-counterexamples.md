# Quantitative clique-minor and chromatic separation

## Target statement

The paragraph below states the target. The arbitrarily large finite witness family in the target has not been constructed or verified here.

For every $M\in\mathbb N$ there is $m\ge\max(M,5)$ and a simple graph on $m$ vertices with independence number at most two and touching-matching number less than $m/100$. A touching matching consists of disjoint two-vertex edges with an edge of the graph between every distinct pair of chosen edges. Let $h(G)$ be the largest number of disjoint connected branch sets with an edge between each pair, and let $\chi(G)$ be the chromatic number. The witness satisfies $h(G)<26m/75+2/3<m/2\le\chi(G)$ and $h(G)<\chi(G)$, with finite $\chi(G)$ equal to the image of its natural value; the fractional bounds are rational comparisons.

## Depends on

- [Finite simple graph](fin-graph.md)
- [Complete graph on a finite vertex set](clique-fin-graph.md)

## Proof depends on

- [Graph minor relation](is-minor.md)
- [One-step graph minor](minor-step.md)

## Branch sets and minor steps

A branch-set model of $K_k$ in $G$ consists of $k$ disjoint, nonempty vertex sets, each connected by edges within that set, with an edge of $G$ between each pair of sets. The sets need not cover the graph. To obtain a minor from the model, delete vertices outside the sets. In each set contract the edges of a spanning tree, one at a time. Contraction keeps adjacency between distinct images whenever there was an edge between their preimages. Thus each set becomes one vertex, the edges between sets give every edge of $K_k$, and the resulting simple graph is isomorphic to $K_k$.

Conversely, follow any sequence of minor steps from $G$ to $K_k$. Give each current vertex a set of original vertices, starting with its singleton. Maintain two facts: these sets are disjoint, nonempty and connected, and each current edge has an original edge joining its endpoint sets. An isomorphism relabels the sets; a vertex deletion drops its set; an edge deletion keeps the sets and only removes an edge obligation. Contracting an edge merges its two sets. The original edge witnessing the contracted edge makes their union connected. Each new edge between distinct images comes from a previous edge, so it too has an original witness. At $K_k$ the surviving sets therefore form a branch-set model. This is a graph-theoretic translation between the two descriptions: the linked minor relation is defined by steps, not by a family of branch sets.

## Matching–minor bound

Let $G$ be any finite nonempty simple graph, $m=|V(G)|$, and $c$ the maximum size of a touching matching (the empty matching is allowed). Consider any branch-set model of $K_k$. Let $s,p,q$ count its sets of size one, size two and size at least three, respectively. Disjointness gives $m\ge s+2p+3q$; since $k=s+p+q$, it follows that

$$
3k\le m+2s+p.
$$

Write $s=2a+r$, with $r\in\{0,1\}$. The singleton vertices form a clique, so pair $2a$ of them into $a$ edges, leaving $r$ vertices unpaired. Take also the edge in each of the $p$ size-two sets: its endpoints are adjacent by connectedness. All $a+p$ edges are vertex-disjoint. They touch pairwise for three reasons:

- Two edges made from singletons touch because their vertices belong to the singleton clique.
- Two edges from size-two sets touch because an edge between the sets has one endpoint on each chosen edge.
- For a paired singleton edge $uv$ and a size-two set $\{x,y\}$, the branch sets $\{u\}$ and $\{x,y\}$ are adjacent. Thus $u$ is adjacent to $x$ or to $y$, which is enough for $uv$ to touch $xy$.

Consequently $a+p\le c$. Using $p\ge0$ and $r\le1$ gives

$$
2s+p=4a+2r+p\le 4(a+p)+2r\le 4c+2.
$$

The maximum $k=h(G)$ is attained: a singleton gives a model, and no model has more than $m$ sets. In the rationals we therefore have

$$
h(G)\le \frac{m+4c+2}{3}.
$$

No independence hypothesis was used. In $K_3$, the three singleton sets give $h=3$ and $c=1$, so $3h=m+4c+2$; the odd remainder matters. In a nonempty edgeless graph, $c=0$ and $h=1$. Two disjoint edges alone need not touch: in the graph consisting of two disjoint edges, the ordinary matching number is two but $c=1$.

## Conditional chromatic comparison

Now suppose $m\ge5$, $c<m/100$ and $\alpha(G)\le2$, where $\alpha(G)$ is the largest size of a vertex set containing no edge. The strict matching hypothesis gives

$$
h(G)\le \frac{m+4c+2}{3}<\frac{m+4(m/100)+2}{3}=\frac{26m}{75}+\frac23.
$$

The difference between $m/2$ and this last expression is $(23m-100)/150$, positive for $m\ge5$. To compare with the ordinary chromatic number, give each vertex its own color. Hence there is a least natural number $t\le m$ for which a proper coloring exists, and a coloring with $t$ colors realizes it. Every color class is independent and so has at most two vertices. Counting the $m$ vertices by their classes gives $m\le2t$.

Thus, using natural values inside the rational comparisons,

$$
h(G)<\frac{26m}{75}+\frac23<\frac m2\le t.
$$

The ordinary extended chromatic number is the infimum, in $\mathbb N\cup\{\infty\}$, of the natural palette sizes admitting a proper coloring. Here those sizes have least element $t$, so the infimum is the finite image of $t$, not $\infty$. The embedding of the naturals preserves and reflects strict order: $h(G)<t$ also gives $h(G)<\chi(G)$ in the extended naturals. This argument uses ordinary proper vertex coloring, not list coloring or fractional coloring.

## Expansion

What remains for the target is existence: for **each** $M$, exhibit a finite graph of order $m\ge\max(M,5)$ and verify both $\alpha(G)\le2$ and $c<m/100$ for that same graph. The inequalities above give the separation **if** those witnesses exist; they do not supply even one counterexample to the ordinary Hadwiger inequality.

## Sources

The references attached to the target distinguish the [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HadwigerCounterexample.lean#L38-L48) and its [scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/157.md) from the [matching–minor passage](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/HadwigerMatching/Main.lean#L9-L20) and the [passage cited for its application](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/HadwigerCounterexample/Main.lean#L101-L119). A target statement is not a proof of the witness premise.
