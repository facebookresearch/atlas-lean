# The large-even Yao–Yao graph spans trapezoidal Yao edges away from grid rays

Let $k\geq42$ be an integer and $P$ a finite set of distinct planar sites that [avoid the grid rays](trapezoidal-yao-graph.md) for $2k$ sectors. Use the same fixed site priority at each apex for outgoing ties and trapezoidal first-contact ties. There is a bound $\rho_k$ depending only on $k$, with $\rho_k=\sqrt2+O(k^{-1})$ as $k\to\infty$, such that if the arc from $u$ to $v$ is in $TY_{2k}(P)$, then

$$
d_{YY_{2k}(P)}(u,v)\leq\rho_k\|u-v\|.
$$

The distance is in the underlying undirected $YY_{2k}(P)$. The comparison does not assert that the arc survives incoming-edge pruning.

## Depends on

- [Trapezoidal Yao graphs](trapezoidal-yao-graph.md), for the selected arc, the grid-ray condition and contact priorities.
- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), with the same left-closed sectors and Euclidean shortest-path length after forgetting orientations.

## Proof depends on

- The shared angular grid identifies the initial $TY_{2k}$ choice as a first-pass Yao edge. Every ray of its ordinary sector is inside the critical arc's angular interval (the endpoints are grid rays). A site in that sector with smaller distance would contact sooner, and any tied contact is ordered by the same outgoing priority. If receiver pruning drops the arc, the retained arc from $w$ to $v$ satisfies $\|w-v\|\leq\|u-v\|$.
- [Stretch bound for the trapezoidal Yao graph away from grid rays](trapezoidal-yao-spanners.md), applied above the baseline, and [a short trapezoidal path below an empty curved trapezoid](short-path-below-empty-trapezoid.md), applied below it. In both cases the comparison path uses only edges strictly shorter than $uv$.

## Proof sketch

Normalize the selected shape to $T_\theta$, with $u=o$, $p=(1,0)$ and $\|u-v\|=1$. Write $h=\pi/k$, $\theta=\lceil k/4\rceil h$, and $\tau=\tau_{2k}$. Set $v=(\cos\phi,\sin\phi)$ and $w=v-s(\cos a,\sin a)$ with $s=\|w-v\|\in(0,1]$. The angles $a,\phi$ belong to the same angular grid interval after reversing the receiver rays. In particular both lie in $(0,\theta)$ and $|a-\phi|<h$. Hence $\|u-w\|<1$ by the law of cosines. The normalized open trapezoid is empty of sites.

**Above the baseline.** The inequalities $0<y_w<\sin\theta$, $x_w<1$, and $\|u-w\|<1$ show that $w\notin T_\theta$ implies $\|p-w\|\geq1$; if $x_w\leq0$ this follows directly. Put $R=2\sin h$. Along the segment $v-t(\cos a,\sin a)$ for $0\leq t\leq1$, the initial norm is $1$, and the final norm is at most $2\sin(h/2)<R$. At its first crossing of norm $R$, the component along angle $a$ is at least $\sqrt{3}\sin h$ and the perpendicular component has absolute value at most $\sin h$. The crossing therefore has horizontal coordinate at least $(\sqrt3\cos\theta-\sin\theta)\sin h>R^2/2$: use $\cos\theta>3/5$, $\sin\theta<4/5$, and $h\leq\pi/42$. It is in the open unit disk about $p$, as is $v$. By convexity of that disk and of the radius-$R$ disk about $u$, a point of the segment outside the first disk is strictly within the second. Thus $\|u-w\|<R$ and the trapezoidal stretch path to $w$ has length less than $\tau R<1$. Taking $\rho_k\geq (1-\tau R)^{-1}$ leaves enough length to append the retained edge $wv$ after replacing the shorter trapezoidal edges by induction.

**Below the baseline.** Here $s\sin a>\sin\phi$, so $a>\phi$ and $0<\cos\phi-s\cos a=x_w<1$. To see that $\varphi(wp)\leq h$, write the inequality as $s\sin(a-h)\leq\sin(\phi-h)+\sin h$. If $a\leq h$, then $0<\phi<a\leq h$ and the left side is nonpositive while the right side is positive. Otherwise the common grid interval gives $\phi>h$ and $a-h<\phi$. Now $s\sin(a-h)<\sin\phi\leq\sin(\phi-h)+\sin h$. Thus $|y_w|\leq(1-x_w)\tan h$. Also $s=(\cos\phi-x_w)/\cos a\leq (1-x_w)\sec(\theta+h)$. The path from the short-path lemma has edges of length at most $\|u-w\|<1$ and total length at most $x_w+(2\tau+1)|y_w|$. Induction and appending $wv$ therefore give the desired bound if

$$
\rho_k\geq\frac{\sec(\theta+h)}{1-(2\tau+1)\tan h}.
$$

Both denominators are positive: $\tau\cdot2\sin h<1$ and $(2\tau+1)\tan h<1$ at $h=\pi/42$ and decrease as $h$ decreases. The maximum of the two sufficient bounds is $\sqrt2+O(k^{-1})$.

## Expansion

Develop the induction on trapezoidal edge lengths, including the normalized competitor geometry and the positive length budget for the retained edge in both branches. Keep the grid-ray exclusion and compatible outgoing choices when identifying the initial arc.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §4, Lemma 12 and Figure 6, pp. 62:10–62:11. The argument above uses a weaker upper-half-plane budget with the same asymptotic consequence; it does not require the paper's sharper weighted ratio.
