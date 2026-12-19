# Endpoint mean oscillation with the gradient on the same ball

Let $n\ge2$ and let $u\in W^{1,1}_{\mathrm{loc}}(\mathbb R^n)$ be real valued, so $u$ and its first weak derivatives are locally Lebesgue integrable. For **every** open ball $B=B(x,r)$ of positive radius, put $u_B=|B|^{-1}\int_Bu(y)\,dy$. Then

$$
\left(\frac{1}{|B|}\int_B |u(y)-u_B|^{n/(n-1)}\,dy\right)^{(n-1)/n}
\le C(n)\,r\,\frac{1}{|B|}\int_B |\nabla u(y)|\,dy.
$$

Both averages are on the same ball. No global integrability or boundary condition is imposed.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Weak derivative](../is-weak-deriv.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Median of a measure on the real line](../../../../Probability/distributions/distribution-functions/median-of-a-distribution/is-median.md): use the law of $u$ under normalized volume on $B$. At a median $m$ both $\{u\ge m\}$ and $\{u\le m\}$ have at least half the ball volume, so each of $v=(u-m)_+$ and $v=(m-u)_+$ vanishes on at least half of $B$.
- [Continuity of measures from below and from above](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md): Lemma 5.27 treats bounded Lipschitz data: it states both half-volume inequalities, proves the one for $\{u\ge m\}$, and leaves the other as an exercise. For the local Sobolev input, the needed bridge uses only that $u$ is finite almost everywhere on $B$: set $m=\sup\{t:|B\cap\{u\ge t\}|\ge |B|/2\}$. The two tails at $\pm\infty$ make $m$ finite. Letting thresholds increase to $m$ gives $|B\cap\{u\ge m\}|\ge |B|/2$; letting thresholds strictly above $m$ decrease to $m$ gives $|B\cap\{u>m\}|\le |B|/2$.
- [Shifted superlevel bound from a half-volume zero set](shifted-superlevel-bound-from-a-half-volume-zero-set.md): for each $j\in\mathbb Z$ clip $2^{1-j}v-1$ to $[0,1]$, obtaining $v_j$. Take $a=(v_j)_B$ and $\lambda=1/2$. On $A_j=\{2^j<v\le2^{j+1}\}\cap B$ the clipped value is one; the shifted strict superlevel then has threshold $1/4$.
- [Ball mean oscillation bounded by the gradient potential](ball-mean-oscillation-bounded-by-the-gradient-potential.md): put $q=n/(n-1)$. The potential bound for $v_j$, Remark 5.23(2), and the weak maximal estimate give $|A_j|\le C(n)2^{-jq}(\int_{A_{j-1}}|\nabla v|)^q$. Since $v\le2^{j+1}$ on $A_j$, the integral of $v^q$ over $B$ is **at most** $\sum_j2^{(j+1)q}|A_j|$. The strips are disjoint, and the sum of the $q$-th powers of their gradient masses is bounded by the $q$-th power of the total mass.
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): combine the estimates for the two median parts and replace the median by the mean, using that the absolute difference of the two centers is bounded by the mean absolute deviation from the median.
- [Weak gradient of a dyadic Sobolev clip](weak-gradient-of-a-dyadic-sobolev-clip.md): the clipped gradient has magnitude $2^{1-j}|\nabla v|$ on the preceding strip and vanishes almost everywhere outside it.
- [Endpoint measure bound for a dyadic strip on a ball](endpoint-measure-bound-for-a-dyadic-strip-on-a-ball.md): the weak maximal estimate at the shifted threshold $1/4$ bounds each strip by the preceding strip's gradient mass to the power $n/(n-1)$, with the dyadic scaling factor.

## Expansion


The dyadic clip identity and the endpoint strip estimate supply the gradient localization and weak maximal steps in the proof of Theorem 5.28. Justify the passage from smooth functions to local $W^{1,1}$ data in the same-ball gradient potential estimate (Kinnunen, §5.3, Remark 5.23(1), pp. 134–135).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.3, Theorem 5.28, pp. 138–139](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=141); [Lemmas 5.26–5.27, pp. 137–138, for the level-set and median inputs](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=140).
