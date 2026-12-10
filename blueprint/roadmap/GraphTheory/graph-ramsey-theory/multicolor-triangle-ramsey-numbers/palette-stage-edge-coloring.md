# Edge coloring for one palette stage

This construction follows the openai/ten-proofs development at revision 94bc0feb. Start with a complete graph on $V$ whose edges have colors in $[N-t]$. For each old edge color choose a proper vertex labeling by $[j]$ of the graph formed by its edges. Here $[k]=\{0,\ldots,k-1\}$, subtraction is in the natural numbers, and $j\le H$. Take a finite $s$-separated family $\mathcal F$ of $t$-subsets of $[N]$ and a coordinate-covering pair $f,g$ on $[H]^s$.

The new complete graph has vertex set $\mathcal F\times V$ and edge-color set $[N]$. In the block indexed by $P\in\mathcal F$, relabel each old edge color by the chosen bijection $[N-t]\to[N]\setminus P$. Thus $P$ is the set of colors **excluded** from the relabeling, not the colors available to it. For an active color $c\notin P$, write $\ell_{P,c}(u)$ for the old vertex label of $u$ in the color class mapped to $c$.

For an edge between different blocks, put its endpoints $(P,u),(Q,v)$ in increasing order of the fixed enumeration of $\mathcal F$. Take the selected injections $A:[s]\hookrightarrow Q\setminus P$ and $B:[s]\hookrightarrow P\setminus Q$. Form the words $x_i=\ell_{P,A(i)}(u)$ and $y_i=\ell_{Q,B(i)}(v)$, viewing $[j]$ inside $[H]$. Assign the edge color by this rule:

1. If some $i$ satisfies $x_i=f(y)_i$, use $A(i)$ for the least such $i$.
2. Otherwise use $B(i)$ for the least $i$ satisfying $y_i=g(x)_i$. This is the other alternative in the coordinate-covering condition.

In the recursion from stage $r$ to stage $r+1$, the inputs are $t=as$, $N=(r+1)as$, and $j=r+1$. The starting graph is a single vertex with no edge colors. The last stage uses $Has$ available edge colors, not $Has$ vertex labels.

## Depends on

- [Separated palette families](separated-palette-families.md)
- [Coordinate-covering pairs](coordinate-covering-pairs.md)
- [Palette stage parameters](palette-stage-parameters.md)

## Sources

- [OpenAI, relabeling and active vertex labels](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L94-L111), [`paletteBlockLabel`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L151-L158)
- [First matching coordinate](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L826-L837), [block words](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L936-L962), and [ordered difference lists](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1182-L1216)
- [The within-block and cross-block rules](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1297-L1319), [`recursivePaletteColouring`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1355-L1370)
- [The initial graph](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2000-L2007) and [the recursive choice of parameters](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2054-L2085)
