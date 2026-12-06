# Tangent-plane test for stability against phase splitting

At fixed temperature and pressure, solving the phase-balance equations does not certify that a homogeneous mixture minimizes Gibbs energy. A single trial composition below the feed's tangent plane disproves stability.

Use one candidate phase model with finite molar Gibbs energy $g$ on the closed composition simplex $S$ of finitely many components. Neglect interfacial energy. Let $z$ be in the relative interior of $S$ and suppose $g$ is differentiable there at $z$ relative to the affine hull, with derivative $L$ on the zero-sum directions. Define the tangent-plane distance in energy per mole by

$$
D_z(w)=g(w)-g(z)-L(w-z),\qquad w\in S.
$$

Then $D_z(w)\ge 0$ for **every** $w\in S$ if and only if no finite split into phases described by this same model lowers the molar Gibbs energy: for all phase fractions $\lambda_j\ge0$ and compositions $w_j\in S$ with $\sum_j\lambda_j=1$ and $\sum_j\lambda_jw_j=z$, one has $\sum_j\lambda_jg(w_j)\ge g(z)$. This is a global test; equality does not exclude coexistence.

For sufficiency, sum the tangent-plane bounds with weights $\lambda_j$; the linear terms cancel by the material balance. Conversely, if $D_z(w)<0$, put a fraction $\varepsilon$ at $w$ and the rest at $v=(z-\varepsilon w)/(1-\varepsilon)$. For all sufficiently small $\varepsilon>0$, $v\in S$ because $z$ is interior. Differentiability at $z$ gives

$$
\varepsilon g(w)+(1-\varepsilon)g(v)-g(z)=\varepsilon D_z(w)+o(\varepsilon)<0
$$

for all sufficiently small positive $\varepsilon$. Merely finding $D_z(z)=0$ says nothing about the sign elsewhere. A competing phase with a different energy model must be tested separately; the equivalence above quantifies only over the specified model.

## Expansion

Statement prerequisites:

- [Mole fraction of a component](../../amounts-and-stoichiometry/amount-of-substance-and-molar-mass/mole-fraction.md), for the phase compositions and their material balance.

Proof prerequisites:

- [Supporting gradient](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/supporting-gradient/is-supporting-gradient.md): the nonnegative tangent-plane condition is the affine support inequality on the composition simplex. The reverse implication uses the first-order expansion at the feed, not convexity of the phase model.

## Sources

- M. L. Michelsen, [The isothermal flash problem. Part I. Stability](https://doi.org/10.1016/0378-3812(82)85001-2), *Fluid Phase Equilibria* 9 (1982), 1–19, Gibbs' tangent-plane criterion.
- J. Gernert, A. Jäger and R. Span, [Calculation of phase equilibria for multi-component mixtures using highly accurate Helmholtz energy equations of state](https://www.sintef.no/globalassets/project/impacts/phase-equilibria-gernert-et-al-fpe-2014.pdf), *Fluid Phase Equilibria* 375 (2014), 209–218, the tangent-plane condition and §3.1.3 on testing trial phases.
