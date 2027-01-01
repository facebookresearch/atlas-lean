# Interpolation inequality for second-order Hölder norms on balls

For a ball $B \subset \mathbb R^n$ and a function $g$ on $B$ with values in a Euclidean space let $\|g\|_B = \sup_B |g|$, and for $0 < \alpha < 1$ let

$$
[g]_{\alpha; B} = \sup_{x, y \in B,\ x \ne y} \frac{|g(x) - g(y)|}{|x - y|^\alpha} .
$$

Let $n \ge 1$, $0 < \alpha < 1$ and $\varepsilon > 0$. There is a constant $C = C(n, \alpha, \varepsilon)$ such that for every open ball $B$ of any radius $R > 0$ and every bounded $u \in C^2(B)$ with $[D^2 u]_{\alpha; B} < \infty$

$$
R\, \|D u\|_B + R^2 \|D^2 u\|_B \le \varepsilon R^{2 + \alpha} [D^2 u]_{\alpha; B} + C \|u\|_B .
$$

Moreover $[u]_{\alpha; B} \le (2R)^{1 - \alpha} \|D u\|_B$ and $[D u]_{\alpha; B} \le (2R)^{1 - \alpha} \|D^2 u\|_B$.

## Depends on

- [Hölder space $C^{r,\alpha}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-holder.md), for Hölder continuity of the second derivatives

## Proof depends on

- [Compactness of a closed equicontinuous family](../../../../../Topology/uniform-spaces/arzel-ascoli-for-bounded-continuous-functions/compactness-of-a-closed-equicontinuous-family.md)

## Expansion

A good expansion reduces the inequality to the unit ball by scaling, and proves it there by a compactness argument for a sequence of functions that violate it.

## Sources

- ATLAS, [Hölder space $C^{r,\alpha}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-holder.md), for the definitions only. The main result is derived here.
