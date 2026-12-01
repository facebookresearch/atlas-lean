# Rankin–Selberg series of a weight-two cusp form near its pole

Let $N \ge 1$, let $f = \sum_{n \ge 1} a_n q^n$ be a nonzero cusp form of weight $2$ for $\Gamma_0(N)$, let
$\zeta_N(s) = \prod_{p \nmid N} (1 - p^{-s})^{-1}$, and let

$$T(w) = \zeta_N(2w - 2) \sum_{n \ge 1} |a_n|^2 n^{-w},$$

which converges absolutely for $\operatorname{Re} w > 3$. Then there is a real number $r > 0$ such that $T(w) - r/(w - 2)$
extends to a holomorphic function $G$ on an open set containing the half-plane $\operatorname{Re} w \ge 2$; and for every such
$G$ and every $\sigma_1 \ge 2$, $G$ is of exponential type less than $\pi/2$ on the strip $2 \le \operatorname{Re} w \le \sigma_1$: it is bounded
by $C e^{c |\operatorname{Im} w|}$, for some constants $C \ge 0$ and $0 \le c < \pi/2$, on $2 \le \operatorname{Re} w \le \sigma_1$, $|\operatorname{Im} w| \ge 2$.

$T(w)$ is the function $L_{f,f}(w - 1)$ of Rankin's theorem on the convolution of two cusp forms of weight $2$ on
$\Gamma_0(N)$, which continues it meromorphically, with only a simple pole at $w = 2$ on $\operatorname{Re} w > 3/2$, of residue a
positive multiple of the Petersson norm $\langle f, f \rangle > 0$ of $f$. By that theorem's identity, the completed function
$(2\pi/\sqrt N)^{-2(w-1)} \Gamma(w - 1) \Gamma(w) T(w)$ is a combination of integrals of $|f|^2 y^2$ against the completed Epstein zeta
functions $\Lambda(Nz/d, w - 1)$, $d \mid N$, and bounds for these, uniform in $z$ near the cusps of $\Gamma_0(N)$ and polynomial in
$|\operatorname{Im} w|$, with the exponential decay of $f$ at the cusps, bound it on vertical strips. Dividing by the $\Gamma$-factors and
interpolating by the Phragmén–Lindelöf principle between a line to the left of $\operatorname{Re} w = 2$ and a line
$\operatorname{Re} w = 3 + \varepsilon$, where $T$ is bounded by absolute convergence, gives the exponential type less than $\pi/2$.
The coefficients satisfy $|a_n| = O(n)$, as for every cusp form of weight $2$, which gives the absolute convergence.

Rankin's theorem on the convolution of two cusp forms (af_403e768dff22051eb087cc42), the unfolding identity
(af_2052bb637a8263c54d935f3d) and the continuation of the Eisenstein series of $\Gamma_0(N)$ at $\infty$
(af_f570b52b01021e2126b0ce86) are pages of the open pull request #11384, in
`deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-the-rankin-selberg-continuation/`; this page should
link the first two when #11384 merges.

The exponential type above is what the [symmetric square](symmetric-square-of-weight-two-newform.md) needs.

## Expansion

This node is still to be broken down. A good expansion states and links, each with a source that proves it:

- Rankin's theorem on the convolution of two cusp forms of weight $2$ on $\Gamma_0(N)$: the meromorphic continuation of
  $T(w)$, with only a simple pole at $w = 2$ on $\operatorname{Re} w > 3/2$, of residue a positive multiple of $\langle f, f \rangle$;
- the identity expressing the completed function through the completed Epstein zeta functions $\Lambda(Nz/d, w - 1)$,
  $d \mid N$, with bounds for these polynomial in $|\operatorname{Im} w|$ and uniform in $z$ near the cusps of $\Gamma_0(N)$;
- the Phragmén–Lindelöf interpolation in a vertical strip that turns these bounds into the exponential type above.

## Depends on

- [Cusp form](../cusp-form.md), for cusp forms of weight $2$
- [Congruence subgroup $\Gamma_0(N)$](../congruence-subgroup-gamma0.md)

## Proof depends on

- [Petersson pairing of cusp forms for Γ₀(N)](../petersson-inner-product/petersson.md), for the Petersson norm in the residue
- [Functional equation of the Epstein zeta function of a binary form](../epstein-zeta-binary-functional-equation.md), for the completed Epstein zeta functions and their continuation

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.3, (2.3.3), where the value of the symmetric square at $2$ is given as a Petersson norm, after Ogg, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
