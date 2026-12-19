# Simplex integral for complex divided differences

Let $v_1,\dots,v_n\in\mathbb C$ be pairwise distinct, $n\ge2$, and let $f$ be holomorphic on a neighbourhood of their convex hull. Set $D=\{t\in\mathbb R^{n-1}:t_j\ge0,\ \sum_{j<n}t_j\le1\}$ and $t_n=1-\sum_{j<n}t_j$. Then

$$\sum_{j=1}^n \frac{f(v_j)}{\prod_{i\ne j}(v_j-v_i)} =\int_D f^{(n-1)}\!\left(\sum_{j=1}^n t_jv_j\right)\,dt_1\cdots dt_{n-1}.$$

The integral uses Lebesgue measure in the projected coordinates $t_1,\ldots,t_{n-1}$.



## Related topics

- [Interpolation coefficient from values at distinct nodes](../../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/coefficient-of-a-polynomial-from-its-values.md)

## Expansion


With the denominator factors ordered as $v_j-v_i$, the two-node case is the fundamental theorem of calculus in the projected simplex coordinate. The endpoint recurrence for divided differences at distinct complex nodes and the induction step relating that recurrence to the higher-dimensional simplex integral remain to be developed.

## Proof depends on

- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Two-node divided difference as a segment integral](two-node-divided-difference-as-a-segment-integral.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §10.5, projected simplex convention and Lemma 10.58, identity (10.29), printed pp. 346–347; PWM attributes (10.29) to R. A. DeVore and G. G. Lorentz, *Constructive Approximation* (1993), p. 121; bibliography [DL93], author PDF printed p. 556. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=346).
