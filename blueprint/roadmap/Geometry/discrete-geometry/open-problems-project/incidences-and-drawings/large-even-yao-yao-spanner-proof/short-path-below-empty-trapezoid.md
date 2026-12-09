# A short trapezoidal path below an empty curved trapezoid

Let $k\geq42$, and let a finite set of distinct planar sites $P$ avoid the grid rays for $2k$ sectors, with compatible priorities for outgoing and contact ties. Let $\theta=\lceil k/4\rceil\pi/k$ be the shape parameter of $TY_{2k}$. Take the normalized $T_\theta$ with $o=(0,0)$ and $p=(1,0)$ and suppose $o\in P$ and $P\cap T_\theta=\varnothing$. Let $a=(x_a,y_a)\in P$ satisfy $0<x_a<1$, $y_a\leq0$, and $0<\varphi(ap)<\pi/6$, where $\varphi(ap)$ is the polar angle from $a$ toward $p$.

In the undirected graph underlying $TY_{2k}(P)$, there is a path from $a$ to $o$ with every edge of length **at most** $\|o-a\|$ and with total length at most

$$
x_a+(2\tau_{2k}+1)|y_a|,\qquad
\tau_{2k}=\bigl(1-2\sin(\pi/(2k)+\pi/8)\bigr)^{-1}.
$$

The upper bound on each edge is a property of the constructed path; the total-length estimate alone does not supply it.

## Depends on

- [Trapezoidal Yao graphs](trapezoidal-yao-graph.md), with the parameter, grid-ray condition, and contact selection at $2k$ sectors.
- [Curved trapezoid and its critical arc](curved-trapezoid.md), with the normalized endpoints and the open-region convention.

## Proof depends on

- [A reflected curved trapezoid stays below the baseline outside the original one](reflected-trapezoid-stays-below.md), for the disk and baseline comparison used below.
- [Stretch bound for the overlapping Yao graph](overlapping-yao-spanners.md) and [its transfer to the trapezoidal graph away from grid rays](trapezoidal-yao-spanners.md). The overlapping proof constructs a path whose first edge has length at most the pair distance and whose recursive pair is strictly closer. The whole path has no edge longer than the original pair distance.

## Proof sketch

Follow the iterative construction of Lemma 11. At a current site $u$ with $\varphi(uo)>5\pi/6$, let $\psi$ be the next grid angle after $\varphi(uo)$, so $\psi\leq\pi$. The reflected copy with baseline direction $\psi$ can meet $o$ on its critical arc at scale $r=\|u-o\|$. Grow it to first contact $v$ at scale $\lambda\leq r$. Write $b=u+\lambda(\cos\psi,\sin\psi)$ for the far end of its baseline. Both centers $u,b$ are at or below the horizontal axis, $\|o-u\|\geq\lambda$ and $\|p-b\|>\lambda$. The last inequality follows since the direction from $u$ to $p$ makes an obtuse angle with the direction from $u$ to $b$.

The growing copy has no first site above the baseline: any point $z$ of the closed copy with $y_z>0$ lies strictly inside $T_\theta$. Indeed it lies in the disks of radius $\lambda$ about $u,b$. The left and right intersections of the respective disks with the horizontal axis lie in $[0,1]$, using $0<x_u<1$, $x_b\leq x_u$, and the two distance inequalities. A point above the axis and in both disks is strictly between those intersections in horizontal coordinate. Comparing to those two intersections by the same distance comparison as in Lemma 6 gives $\|p-z\|<1$ and $\|o-z\|<1$. For the latter comparison, if $x_b<0$ then $\|o-z\|\leq\|b-z\|\leq\lambda$ directly. Its height is at most $\lambda\sin\theta<\sin\theta$; the height bound holds since the transformed baseline lies below the axis and $r<1$.

Put $\delta=\psi-\varphi(uo)>0$ and $\beta=\psi-\varphi(uv)$. In the copy, $0\leq\beta<\pi/2$, $\|u-v\|\leq\lambda\leq r$, and the disk about $b$ gives $\|u-v\|\leq 2\lambda\cos\beta$. If $\beta>\delta/2$, then $\cos(\beta-\delta)>\cos\beta$. If $\beta\leq\delta/2$, then $\cos(\beta-\delta)>1/2$. In both cases the law of cosines gives $\|v-o\|<r$. The steps move upwards with direction in $(\pi/3,\pi]$, preserving $\varphi(up)<\pi/6$ whenever the construction continues. In particular $x_u<1$ and $r<1$ persist; continuing with $\varphi(uo)>5\pi/6$ requires $x_u>0$.

On a critical-arc contact use $uv$ itself. Its direction is above $\pi/2$, so its cost is at most the horizontal decrease plus the vertical increase. Otherwise the direction is within $\pi/4$ of vertical. Replace $uv$ by the overlapping path; its cost is at most $2\tau_{2k}$ times the vertical increase, and the absolute horizontal change is at most that increase. In either case the step costs at most the decrease of $x_u+(2\tau_{2k}+1)|y_u|$. At a stopping site other than $o$, use the overlapping path to $o$. The stopping angle is in $(\pi/3,5\pi/6]$, so $\|u-o\|\leq2|y_u|$ and $-x_u\leq|y_u|$. For a stop reached from a previous site $u'$ with $x_{u'}>0$, the disk $\|u'-u\|\leq\|u'-o\|$ gives $-x_u\leq (|y_{u'}|/x_{u'})|y_u|$ if $x_u<0$; an initial stop already has $x_u>0$. This bounds the final path by the remaining potential. Strict decrease of the pair distance to $o$ ensures termination, and the non-strict edge bound survives every path replacement.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §4, Lemma 11 and Figure 5, pp. 62:8–62:10. The path construction supplies the non-strict edge bound used here. The stated range $k\geq42$ is the range used in the next comparison.
