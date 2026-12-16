# Transfer of expansions at several dominant singularities

Let $F$ be holomorphic on $|z|<\rho$, where $0<\rho<\infty$, and suppose that its singularities on $|z|=\rho$ are the distinct points $\xi_1,\ldots,\xi_q$, with $q\ge1$. Suppose $F$ extends holomorphically to the indented disc $U=\bigcap_{j=1}^q \xi_j D$ for one Delta domain $D$ at $1$.

For each $j$, let $A_j$ be a finite complex linear combination of the models $M_{a,b}$. Take one common remainder model $M_{u,v}$. Write $\mathcal E$ for either $O$ or $o$, consistently at every singularity and in the conclusion. Assume

$$
F(z)-A_j(z/\xi_j)=\mathcal E\bigl(M_{u,v}(z/\xi_j)\bigr)
\qquad(z\longrightarrow\xi_j,\ z\in U)
$$

for every $j$. Then the ordinary Taylor coefficients at zero satisfy

$$
[z^n]F(z)=\sum_{j=1}^q \xi_j^{-n}[w^n]A_j(w)
+\mathcal E\bigl(\rho^{-n} n^{\operatorname{Re}u-1}(\log n)^{\operatorname{Re}v}\bigr)
\qquad(n\longrightarrow\infty).
$$

All errors are measured in modulus. Each factor $\xi_j^{-n}$ keeps the phase as well as the magnitude. The conclusion is a sum with a remainder estimate, not a ratio equivalent when the contributions cancel.



## Expansion

Choose one outer radius above $\rho$ sufficiently close to it that the local detours are disjoint and the joining arcs lie inside $U$. For the remainder on each detour, rotate and rescale to the unit case and use the quantitative local contour bound. The modulus of the complex model is comparable to the radial real-exponent weight by the bounded arguments of $1-w$ and $H(w)$ and $|H(w)|\asymp \log(1/|1-w|)$ near $1$, in the coordinate $w=z/\xi_j$. For little-o use an arbitrarily small multiplier near the apex and exponential decay on the other pieces.

For a model integral, close the detour by the complementary arc of the same outer circle in the model's own Delta domain. Cauchy and rescaling then identify the closed integral with the exact scaled model coefficient; the added arc contributes only an exponentially small amount. No deformation to infinity or analyticity of the other models near this detour is needed. Sum the outer and local bounds over the finite number of points.

## Depends on

- [Delta domains](delta-domain.md)
- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Local contour bounds for Delta transfer](local-transfer-contour-bound.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.5, Theorem VI.5 and the little-o variant immediately after it, pp. 398–399](https://ac.cs.princeton.edu/home/AC.pdf).
