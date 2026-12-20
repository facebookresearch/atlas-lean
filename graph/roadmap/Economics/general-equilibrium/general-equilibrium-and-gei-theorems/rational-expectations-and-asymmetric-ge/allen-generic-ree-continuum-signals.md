# Allen generic existence of completely revealing REE

Allen extended Radner's theorem to information ranging over a continuum: if the information variable lies in a compact manifold of dimension smaller than the price space, completely revealing rational expectations equilibria exist for an open dense set of economies.

**Setting.** There are $L\ge 2$ commodities and finitely many traders with strictly positive endowments. The distribution of the pooled information $s$ has support in a compact $C^1$ manifold $T$ of dimension $m$, satisfying the technical conditions of the source. For $t\in T$ the full-communication economy $\mathcal{E}_t$ gives trader $i$ the utility $v_i(x,t)=\mathbb{E}[u_i(x,\cdot)\mid s=t]$, smooth, strictly increasing and differentiably strictly concave in $x$, and smooth in $t$. Prices lie in the open simplex $\Delta^\circ$ of dimension $L-1$. Economies carry the source's topology on state-dependent utility profiles, which controls derivatives in $(x,t)$.

**Theorem (Allen 1981).** Suppose

$$
m<L-1.
$$

Under Allen's manifold and distribution hypotheses, an open dense set of economies has a full-communication equilibrium price function that is one-to-one on a set of full probability when $m<L-1$. Thus observing the equilibrium price reveals the full-communication characteristics almost surely. The stronger dimension bound $2m<L-1$ is used for everywhere injectivity.

**Boundary cases.** For $m=0$ ($T$ finite) this recovers Radner's finite theorem. The dimension count is sharp in the sense that for $m=L-1$ there are robust examples without any rational expectations equilibrium.

## Expansion

- For generic utility profiles, full-communication equilibrium prices admit a smooth selection $t\mapsto p^*(t)$ on $T$ by regularity and the implicit function theorem.
- Perturbations of utilities localized near individual points of $T$ act on $p^*$ freely enough to apply a transversality theorem to the pair map $(t,t')\mapsto p^*(t)-p^*(t')$ off the diagonal.
- The dimension condition makes coincidences nongeneric, giving injectivity on an open dense set; compactness of $T$ makes the property open.
- Injectivity and continuity on compact $T$ make $p^*$ a homeomorphism onto its image, so conditioning on the price equals conditioning on $s$.

## Depends on

- [Noisy rational expectations price function](noisy-ree-price-function.md)

## Proof depends on

None.

## Sources

- Allen, B. (1981). [Generic existence of completely revealing equilibria for economies with uncertainty when prices convey information, *Econometrica* 49, 1173-1199](https://doi.org/10.2307/1912749).
