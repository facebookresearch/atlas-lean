# Butz-Cowan graphical calculus for transients in dendritic trees

For a passive dendritic tree of arbitrary geometry, the Laplace-transformed voltage response between any two points is obtained by finitely many graphical rules built from hyperbolic segment transfer factors and admittance addition at branch points.

Let a finite passive dendritic tree consist of uniform cylinders, each obeying the cable equation $\lambda_j^2 \partial_x^2 V = \tau_j \partial_t V + V$ with length constant $\lambda_j > 0$, time constant $\tau_j > 0$ and characteristic conductance $g_j > 0$, joined with continuity of voltage and conservation of current, and let $\hat V(s)$ denote Laplace transforms with $\operatorname{Re} s > -1/\max_j \tau_j$.

**Theorem (Butz and Cowan, 1974).** Under the hypotheses above, the input admittance of a subtree seen from its root and the transfer function from current injection at point $a$ to voltage at point $b$ are rational expressions in the functions $\cosh(q_j \ell_j)$ and $\sinh(q_j \ell_j)$, with $q_j = \sqrt{1 + s\tau_j}/\lambda_j$, obtained recursively: a segment of length $\ell_j$ terminated by admittance $Y$ presents the admittance

$$
Y_{\mathrm{in}}(s) = g_j q_j\lambda_j \, \frac{Y + g_j q_j \lambda_j \tanh(q_j \ell_j)}{g_j q_j \lambda_j + Y \tanh(q_j \ell_j)} ,
$$

admittances of daughter subtrees add at a branch point, and the voltage transfer along the path from $a$ to $b$ is the product of the segment transfer factors; inverting the Laplace transform gives the transient response.

## Depends on

None.

## Proof depends on

- [Rall's equivalent-cylinder theorem for passive dendritic trees](../../hodgkin-huxley-model/cable-theory-of-dendrites/ralls-equivalent-cylinder-theorem-for-passive-dendritic-trees.md)
- [The sealed-cable Green's function solves the cable equation for t > 0](../../time-dependent-passive-cable-equation/is-cable-solution-sealed-green.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Laplace-transformed cable equation on one segment and its two-port transfer relation.
2. Rules for series composition and branching addition of input admittances.
3. Transfer function between arbitrary points and its inversion to the transient response.

## Sources

- [E. G. Butz and J. D. Cowan, *Transient potentials in dendritic systems of arbitrary geometry*, Biophys. J. 14 (1974), 661-689](<https://doi.org/10.1016/S0006-3495(74)85943-6>)
