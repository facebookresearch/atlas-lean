# The wedge product of classical forms

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds, and let $M$ be a
manifold. For classical
$R$-valued differential forms $\omega$ of degree $k$ and $\theta$ of degree $l$ on $M$, their
**wedge product** is the classical $(k+l)$-form

$$
(\omega\wedge\theta)(t_1,\dots,t_{k+l})=\sum_\sigma\mathrm{sign}(\sigma)\,
\omega\bigl(t_{\sigma(1)},\dots,t_{\sigma(k)}\bigr)\cdot\theta\bigl(t_{\sigma(k+1)},\dots,t_{\sigma(k+l)}\bigr),
$$

where $\sigma$ ranges over the $(k,l)$-shuffles, the permutations of $\{1,\dots,k+l\}$ with
$\sigma(1)<\dots<\sigma(k)$ and $\sigma(k+1)<\dots<\sigma(k+l)$.

## Depends on

- [Classical differential forms](classical-differential-form.md)
- [Manifolds and their neighbour relations](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §4.7, the standard formula for $\wedge$ in terms of shuffles in the proof of Theorem
  4.7.3. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
