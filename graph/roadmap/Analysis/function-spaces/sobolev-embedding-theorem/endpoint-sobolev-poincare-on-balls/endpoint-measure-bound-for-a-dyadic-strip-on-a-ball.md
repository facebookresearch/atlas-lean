# Endpoint measure bound for a dyadic strip on a ball

**Lemma (Kinnunen, §5.3, proof of Theorem 5.28, pp. 138–139).** Let $n\ge 2$ and let $B$ be an open ball of positive radius in $\mathbb R^n$. Suppose $v\in W^{1,1}_{\mathrm{loc}}(\mathbb R^n)$ is nonnegative almost everywhere and $|\{y\in B:v(y)=0\}|\ge |B|/2$, where $|\cdot|$ on sets denotes Lebesgue measure. For each integer $k$ put $A_k=\{y\in B:2^k<v(y)\le 2^{k+1}\}$. With $q=n/(n-1)$, there is a constant $C(n)$ depending only on $n$ such that for every integer $j$,

$$
|A_j|\le C(n)2^{-jq}\left(\int_{A_{j-1}}|\nabla v(y)|\,dy\right)^q,
$$

where $\nabla v$ denotes the weak gradient.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Weak derivative](../is-weak-deriv.md)

## Proof depends on

- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md): $(v_j)_B$ denotes the mean of the clip over $B$.
- [Shifted superlevel bound from a half-volume zero set](shifted-superlevel-bound-from-a-half-volume-zero-set.md): the clip $v_j=\max\{0,\min\{2^{1-j}v-1,1\}\}$ vanishes on the zero set of $v$ in $B$ and equals one on $A_j$. Lemma 5.26 with $\lambda=1/2$ bounds $|A_j|$ by the measure of $\{y\in B:|v_j(y)-(v_j)_B|>1/4\}$.
- [Ball mean oscillation bounded by the gradient potential](ball-mean-oscillation-bounded-by-the-gradient-potential.md): write $g_j$ for $|\nabla v_j|$ on $B$ extended by zero and $G_j=\int_{\mathbb R^n}g_j$. Remark 5.23(2) at $p=1$ gives $|v_j-(v_j)_B|^q\le C(n)(Mg_j)G_j^{1/(n-1)}$ almost everywhere on $B$, with $M$ the Hardy–Littlewood maximal operator. If $G_j=0$, the shifted superlevel set is null. Otherwise, outside the exceptional null set in the potential bound, membership in that set implies $Mg_j>c(n)G_j^{-1/(n-1)}$ for a positive dimensional constant $c(n)$. The weak $L^1$ maximal estimate, Theorem 5.3(1) as used on pp. 138–139, bounds its measure by $C(n)G_j^{1+1/(n-1)}=C(n)G_j^q$.
- [Weak gradient of a dyadic Sobolev clip](weak-gradient-of-a-dyadic-sobolev-clip.md): substitute $G_j=2^{1-j}\int_{A_{j-1}}|\nabla v(y)|\,dy$ and absorb $2^q$ into the dimensional constant.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §5.3: [Remark 5.23(2), p. 135](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=138); [Lemma 5.26, p. 137](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=140); [proof of Theorem 5.28, pp. 138–139](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=141), the maximal-function bound for the dyadic strips.
