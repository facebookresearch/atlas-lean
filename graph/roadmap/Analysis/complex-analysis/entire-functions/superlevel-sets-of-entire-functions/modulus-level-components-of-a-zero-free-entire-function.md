# Modulus level components of a zero-free entire function

Let $f:\mathbb C\to\mathbb C$ be entire, nonconstant and nowhere zero. For every $M>0$, the level set

$$L_M=\{z\in\mathbb C:|f(z)|=M\}$$

is nonempty, and each of its connected components is unbounded.

## Depends on

- [Entire functions](../growth-of-entire-functions-along-continua/entire.md): $f$ is holomorphic on the whole plane, not merely near a particular level set.
- [Connected components of a planar set](../../zeros-of-polynomials/lemniscates-of-polynomials/convexity-of-lemniscate-components-erdos-problem/components-in.md): the components are taken in the equality set $L_M$, not in either of the regions on its two sides.

## Proof depends on

- [An entire function of sublinear growth is constant](../liouville-type-theorems/exists-const-of-differentiable-of-tendst.md) and the [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): a bounded entire function has sublinear growth. Both $f$ and $1/f$ are entire and nonconstant, so both are unbounded. Choose one point with $|f|>M$ and another with $|f|<M$. Along the segment between them, $|f|$ must attain $M$.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md) and [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): expand the entire function $f'/f$ about zero as $\sum_{n\ge0}a_n z^n$. Its Taylor series has infinite radius since the discs can be arbitrarily large. The integrated series $g(z)=\sum_{n\ge0}a_n z^{n+1}/(n+1)$ also has infinite radius and satisfies $g'=f'/f$.
- [A function with zero derivative on a region is constant](../../cauchy-theory/cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): differentiating $fe^{-g}$ gives zero, hence $f=f(0)e^g$. Thus $L_M$ is the level set $\operatorname{Re}g=\log(M/|f(0)|)$, and $g$ is nonconstant.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md) and the [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): suppose $C$ is a bounded component of $L_M$. Its closure is connected and lies in the closed set $L_M$, so maximality gives $\overline C=C$. Thus $C$ is compact. Choose $a\in C$ where $\operatorname{Im}g$ is largest on $C$.
- [Local normal form, nonconstant case](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/exists-eq-add-pow.md) and [An injective holomorphic map is biholomorphic onto its image](../../geometric-function-theory/injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): near $a$ write $g(z)=g(a)+u(z)^m$ in a local coordinate $u$ with $u(a)=0$ and $m\ge1$. Indeed $g$ cannot be constant near $a$, since its Taylor series there represents it on every disc. For sufficiently small $t\ge0$ the arc $z(t)=u^{-1}(t e^{i\pi/(2m)})$ satisfies $g(z(t))=g(a)+it^m$. It starts at $a$ and lies in $L_M$, so it remains in $C$. For $t>0$ it increases $\operatorname{Im}g$, contrary to the choice of $a$. This also rules out a bounded component whose maximum occurs at a critical point.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=81), v1.10 (November 5, 2026), §3.3. The result is posed as an exercise in Exercise 3.3.36, p. 81. Parts (a) and (b) ask for attainment and unboundedness, respectively. The proof above uses the local power coordinate from Theorem 5.1.3, p. 123, applied to $g-g(a)$.
