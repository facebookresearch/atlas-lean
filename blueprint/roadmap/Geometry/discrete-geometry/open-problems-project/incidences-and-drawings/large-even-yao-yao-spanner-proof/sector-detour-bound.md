# Detour bound in a sector

Let $u,v$ be distinct planar points, and put $r=\|u-v\|$. Take the closed sector about $u$ cut off at radius $r$, with angular interval $[\gamma_1,\gamma_2]$. Use a common angular lift for the interval and the direction $\varphi(uv)$ from $u$ to $v$, and suppose that $\gamma_1\leq\varphi(uv)\leq\gamma_2$ and

$$
\alpha=\max\{\varphi(uv)-\gamma_1,\ \gamma_2-\varphi(uv)\}<\pi/3.
$$

For every $w\ne u$ in the closed sector, $\|v-w\|<r$ and

$$
\frac{\|u-w\|}{r-\|v-w\|}\ \leq\ \frac{1}{1-2\sin(\alpha/2)}.
$$

## Depends on

- Euclidean distance, polar angles, and the closed circular sector of a specified radius.

## Proof depends on

- Corollary 4 of the source. For the closed sector, let $w'$ be the point on its circular edge on the ray from $u$ through $w$, and put $s=\|u-w\|$. The chord bound is $\|v-w'\|\leq 2r\sin(\alpha/2)$. Since $w=(1-s/r)u+(s/r)w'$, the triangle inequality gives $\|v-w\|\leq r-s(1-2\sin(\alpha/2))$. This also gives a positive denominator, including when $s=r$.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §2, Lemma 3 and Corollary 4, pp. 62:4–62:5.
