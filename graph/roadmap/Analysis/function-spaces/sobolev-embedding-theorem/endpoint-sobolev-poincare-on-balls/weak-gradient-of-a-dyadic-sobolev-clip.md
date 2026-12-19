# Weak gradient of a dyadic Sobolev clip

**Lemma (Kinnunen, §5.3, proof of Theorem 5.28, pp. 138–139).** Let $n\ge 2$, let $B$ be an open ball of positive radius in $\mathbb R^n$, and let $v\in W^{1,1}_{\mathrm{loc}}(\mathbb R^n)$ be nonnegative almost everywhere. Thus $v$ and its first weak derivatives are locally integrable. For each integer $j$, put $v_j=\max\{0,\min\{2^{1-j}v-1,1\}\}$ on $B$ and set $A_{j-1}=\{y\in B:2^{j-1}<v(y)\le 2^j\}$. Then $v_j\in W^{1,1}(B)$ and, almost everywhere on $B$,

$$
|\nabla v_j|=2^{1-j}|\nabla v|\,\mathbf 1_{A_{j-1}},
$$

where $\mathbf 1_{A_{j-1}}$ is the indicator of the preceding strip and $\nabla$ denotes the weak gradient.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Weak derivative](../is-weak-deriv.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.3, proof of Theorem 5.28, pp. 138–139](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=141). On p. 138 the proof invokes Lemma 2.1 for Sobolev membership of the clip. On the open strip the clip is affine in $v$ with slope $2^{1-j}$, and on each saturated set its gradient vanishes almost everywhere. The weak gradient of $v$ also vanishes almost everywhere on $\{v=2^j\}$, so including that level does not change the gradient identity on pp. 138–139; see also the observation about constant level sets immediately after the proof on p. 139.
