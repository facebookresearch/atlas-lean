# Ruan-Xiao Bogdanov-Takens bifurcation in predator-prey systems with nonmonotonic functional response

A predator–prey system with the nonmonotonic simplified Monod–Haldane response undergoes a codimension-two Bogdanov–Takens bifurcation, whose unfolding gives saddle-node, Hopf and homoclinic bifurcation curves.

Let $x' = rx\Bigl(1 - \dfrac{x}{K}\Bigr) - \dfrac{xy}{a + x^2}$, $y' = y\Bigl(-d + \dfrac{\mu x}{a + x^2}\Bigr)$ on $\mathbb{R}^2_+$, with $r, K, a, d, \mu > 0$.

**Theorem (Ruan and Xiao, 2001).** The system has at most two positive equilibria. For parameters at which the two positive equilibria coalesce into a degenerate equilibrium whose linearization has a double zero eigenvalue, that equilibrium is a cusp of codimension two, and the system undergoes a Bogdanov–Takens bifurcation: in a two-parameter unfolding there are a saddle-node curve, a Hopf curve and a homoclinic curve emanating from the Bogdanov–Takens point,

$$
\operatorname{tr} J = 0, \quad \det J = 0, \quad J \ne 0 \ \text{at the degenerate positive equilibrium}.
$$

Consequently, for parameters near the Bogdanov–Takens point the system can have a unique stable limit cycle or a homoclinic loop, and global analysis shows bistability between a positive attractor and the predator-free state.

## Depends on

None.

## Proof depends on

- [Local Hopf bifurcation theorem](../../../../../Biology/systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The model with nonmonotonic (group defence) functional response, its equilibria and their number.
2. Normal form computation at the degenerate equilibrium showing a cusp of codimension two.
3. Versal unfolding with saddle-node, Hopf and homoclinic bifurcation curves and the resulting global phase portraits.

## Sources

- [S. Ruan and D. Xiao, *Global analysis in a predator-prey system with nonmonotonic functional response*, SIAM J. Appl. Math. 61 (2001), 1445-1472](https://doi.org/10.1137/S0036139999361896)
