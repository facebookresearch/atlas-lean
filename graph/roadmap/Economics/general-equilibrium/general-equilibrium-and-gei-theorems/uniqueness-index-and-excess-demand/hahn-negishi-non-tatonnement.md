# Hahn-Negishi non-tatonnement stability

If trade happens out of equilibrium but markets are orderly, so no trader's excess demand has the opposite sign of the market's, prices and holdings converge to the set of equilibria.

**Setting.** Pure exchange with $\ell$ goods and households $h=1,\dots,H$ having smooth, strictly increasing, strictly quasi-concave utilities with $C^1$ demands $d^h(p,w)$ and indirect utility $v^h$ with $\partial_w v^h>0$. The state is $(p,x^1,\dots,x^H)$ with current holdings $x^h$; target excess demands are $z^h=d^h(p,p\cdot x^h)-x^h$ and $z=\sum_h z^h$. The process satisfies

$$
\dot p=z,\qquad \sum_h\dot x^h=0,\qquad p\cdot\dot x^h=0,\qquad z_k\,z^h_k\ge 0\ \ \text{for all }h,k .
$$

Assume solutions exist for all $t\ge 0$ and remain in a compact set with $p\gg 0$ and $x^h\gg 0$.

**Theorem (Hahn and Negishi 1962).** Every limit point of $(p(t),x(t))$ is an equilibrium of the exchange economy with endowments given by the limiting holdings, that is $z=0$ there.

## Depends on

- [Continuous tatonnement process](continuous-tatonnement-process.md)

## Proof depends on

None.

## Expansion

- Let $V^h(t)=v^h(p,p\cdot x^h)$ be target utility; Roy's identity and $p\cdot\dot x^h=0$ give $\dot V^h=-\partial_w v^h\,\dot p\cdot z^h$.
- The orderly-market condition gives $\dot p\cdot z^h=\sum_k z_k z^h_k\ge 0$, so each $V^h$ is nonincreasing.
- Summing, $\sum_h\dot p\cdot z^h=\|z\|^2$, so $\sum_h V^h$ strictly decreases off equilibrium; LaSalle's principle on the compact set gives the claim.

## Sources

- [Hahn, F. H. and Negishi, T. (1962). A Theorem on Non-Tatonnement Stability. Econometrica 30, 463-469.](https://doi.org/10.2307/1909889)
