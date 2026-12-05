# Critical mass of strict honeycomb bridges to free terminal ports

Set $B_0=1$. For each integer $h>0$ use rows $0\le j<h$ of the honeycomb graph with edges from $U_{i,j}$ to $D_{i,j},D_{i-1,j},D_{i,j-1}$ when present. Let $B_h$ be the sum in the extended nonnegative reals of $(2+\sqrt2)^{-\ell/2}$ over distinct-vertex traces from $U_{0,0}$ to any $D_{i,h-1}$, with $\ell$ the number of listed centers (no extra port weights). Then for some positive real $c,C$ and every $h\ge0$,

$$
c(1+h)^{-1/4}\le B_h\le C(1+h)^{-1/4},
$$

comparing the real bounds by their images in the extended nonnegative reals.

## Depends on

- The [strip bridge lists](bridge-path.md), their [critical vertex weight](weight.md), and the separate convention $B_0=1$.

## Proof depends on

- The [positive-height strip estimate](critical-honeycomb-strip-mass-and-displacement.md): summability of each terminal series and of their real masses over all terminals, and the two-sided estimate for that total.

## Identifying the traces

Fix $h\ge1$. Use $(i,j,\mathrm{false})$ for $U_{i,j}$ and $(i,j,\mathrm{true})$ for $D_{i,j}$. This bijection preserves the row $j$ and takes $U_{0,0}$ to the origin. From $U_{i,j}$ the [steps](step.md) with labels $0,1,2$ land at $D_{i,j},D_{i-1,j},D_{i,j-1}$ respectively. From a down-center the same labels undo those steps: the offsets are $(0,0),(1,0),(0,1)$ instead. Retaining precisely those neighbors in rows $0,\ldots,h-1$ therefore gives the same strip in both directions. No reflection is needed.

Write $T_h$ for the strict traces and $W_h(i)$ for the vertex-simple strip walks from $U_{0,0}$ to $D_{i,h-1}$ in the positive-height estimate. A trace has a nonempty list of pairwise distinct centers. Its last center determines a unique integer $i$ by its first coordinate. Map the trace to $(i,P)$, where $P$ follows the list in its given order. Consecutive centers determine a unique step label because the [three neighbors are distinct](step-injective.md). Conversely, listing the centers of $P$ from its specified start gives a trace: each step is legal, every row is in the strip, simplicity excludes repeats, and the last center has the required side and row. This recovers the original list in one direction and both the terminal index and the ordered walk in the other. Thus $T_h\simeq\bigsqcup_{i\in\mathbb Z}W_h(i)$; there is neither a choice of terminal label nor a second orientation to count.

## Summing the fibers

For a list of $\ell$ centers the walk has $\ell-1$ edges. Since $2\cos(\pi/8)>0$ and $(2\cos(\pi/8))^2=2+\sqrt2$, the [critical activity](critical-activity.md) is $\rho=(2+\sqrt2)^{-1/2}$. Both sides assign the same positive weight $\rho^\ell$: the first and last centers are already listed, and neither port contributes another factor. In particular the alternating list $U_{0,0},D_{0,0},\ldots,U_{0,h-1},D_{0,h-1}$ contributes $\rho^{2h}>0$.

Finite lists over the countable set of centers are countable, hence so are $T_h$ and its terminal fibers. Write $[t]_+$ for the image of a nonnegative real in the extended nonnegative reals. Partitioning the nonnegative series by the bijection gives, without any finiteness assumption,

$$
B_h=\sum_{i\in\mathbb Z}\sum_{P\in W_h(i)}[\rho^{\ell(P)}]_+.
$$

Indeed, a finite set of traces meets only finitely many fibers, and finite selections in finitely many fibers unite to a finite set of traces. Taking suprema of these finite subsums gives the equality. Now use the **summability** in the positive-height strip statement. For each $i$ its inner real series has sum $L_h(i)$, so the inner extended sum is $[L_h(i)]_+$. The real series of these nonnegative $L_h(i)$ is itself summable, with finite sum $S_h$. Consequently $B_h=[S_h]_+<\infty$. The real finite subsums over bridge lists have the same finite supremum $S_h$, so their real series is summable too, and the [real strip mass](strip-mass.md) equals $S_h$. This does not use a value assigned to a nonsummable real `tsum`.

## The one-row check

At $h=1$ no step changes row. The strip is the bi-infinite path with consecutive centers $\ldots,D_{-1,0},U_{0,0},D_{0,0},U_{1,0},\ldots$. A simple walk from the origin cannot turn back. For each $r\ge0$ the two down-centers at edge distance $2r+1$ are $D_{r,0}$ and $D_{-r-1,0}$, with one walk to each; these exhaust the terminals. Both lists have $2r+2$ centers. Since $0<\rho^2=1/(2+\sqrt2)<1$,

$$
B_1=2\sum_{r\ge0}\rho^{2r+2}=\frac{2\rho^2}{1-\rho^2}=2(\sqrt2-1).
$$

## Uniform bounds including height zero

Let $a,A>0$ be the constants of the positive-height input: $a h^{-1/4}\le S_h\le A h^{-1/4}$ for every $h\ge1$. Since $h\le 1+h\le 2h$,

$$
(1+h)^{-1/4}\le h^{-1/4}\le 2^{1/4}(1+h)^{-1/4}.
$$

Together with $B_h=[S_h]_+$ this transfers both bounds. The uniform choices $c=\min\{1,a\}$ and $C=\max\{1,2^{1/4}A\}$ are positive and also give $c\le B_0=1\le C$. The zero-height value is prescribed, not the weight of a walk in an empty strip.

## Expansion

The reduction transfers the positive-height estimate for the **sum over all terminals**; it does not derive that estimate. To compare directly with the cited solution, identify the exact theorem for the extended-real mass and check its start and terminal ports, vertex count, and height-zero convention. No estimate for a prescribed terminal, chord, or concentration of walk length is used or obtained.

## Sources

- [Comparator statement: `OAI.CriticalHoneycomb.finiteBridgeMassEstimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HoneycombBridgeMassSupport.lean#L71-L74)
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/237.md)
- [Associated critical bridge mass construction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/HoneycombChords/BridgeMass.lean)
