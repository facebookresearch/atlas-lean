# Jerison dispersion and the weak axiom

If income effects are positively associated with individual excess demands, as when excess demands are sufficiently dispersed, market excess demand satisfies the weak axiom and equilibrium is unique.

**Setting.** Consumers $h=1,\dots,H$ have $C^1$ demands $x^h(p,w)$ from smooth, strictly monotone, strictly convex preferences, endowments $\omega^h\in\mathbb{R}^\ell_{++}$, and individual excess demands $z^h(p)=x^h(p,p\cdot\omega^h)-\omega^h$. Let $S^h(p)$ be the Slutsky matrix at income $p\cdot\omega^h$, assumed negative definite on $p^\perp$. Define the mean income effect matrix

$$
T(p)=\frac1H\sum_{h=1}^{H}\partial_w x^h(p,p\cdot\omega^h)\,z^h(p)^\top .
$$

**Theorem (Jerison 1999).** If $v^\top T(p)v\ge0$ for all $p$ in the open unit-sum price simplex and all $v$ with $\sum_k v_k=0$, then $z=\sum_h z^h$ satisfies the strict weak axiom; hence the equilibrium price set is empty or a single ray. For the proof, normalize both prices before integrating the derivative along their connecting segment.

**Remarks.** The hypothesis on $T$ is implied by Jerison's dispersion conditions on the distribution of excess demands across consumers.

## Depends on

- [Weak axiom for market excess demand](weak-axiom-for-market-excess-demand.md)

## Proof depends on

- [Wald uniqueness under the weak axiom for market demand](wald-warp-uniqueness.md)

## Expansion

- The Slutsky decomposition gives $Dz(p)=\sum_h S^h(p)-H\,T(p)$.
- Since $S^h(p)p=0$, every $v$ not proportional to $p$ satisfies $v^\top Dz(p)v<0$.
- For non-proportional $p,p'$ put $g(t)=(p-p')\cdot z(p'+t(p-p'))$; then $g'<0$, so $-p'\cdot z(p)<p\cdot z(p')$, which gives the strict weak axiom.
- Uniqueness of the equilibrium ray follows from the strict weak axiom.

## Sources

- [Jerison, M. (1999). Dispersed excess demands, the weak axiom and uniqueness of equilibrium. Journal of Mathematical Economics 31, 15-48.](https://doi.org/10.1016/s0304-4068(98)00056-1)
