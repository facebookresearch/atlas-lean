# Equivalence of ADMM and dual Douglas–Rachford splitting

The Alternating Direction Method of Multipliers (ADMM) applied to $\min_{Ax + Bz = c} f(x) + g(z)$ with penalty parameter $\rho > 0$ is algebraically identical to Douglas–Rachford splitting with parameter $\gamma = \rho$ applied to the Fenchel dual sum $\min_y d_1(y) + d_2(y)$, where $d_1(y) = f^*(-A^\top y)$ and $d_2(y) = g^*(-B^\top y) + \langle c, y \rangle$.

Let $E, F, P$ be finite-dimensional real inner-product spaces, let $f \in \mathcal{F}_{0, \infty}(E)$ and $g \in \mathcal{F}_{0, \infty}(F)$, let $A \colon E \to P$ and $B \colon F \to P$ be linear maps, $c \in P$, and $\rho > 0$. Assume the primal-dual problem satisfies strong Fenchel duality so that the dual functions

$$
d_1(y) := f^*(-A^\top y), \qquad d_2(y) := g^*(-B^\top y) + \langle c, y \rangle \qquad (y \in P)
$$

are proper, lower semicontinuous, and convex, and the ADMM subproblems admit minimizers. Define the Douglas–Rachford auxiliary variable $w^k := y^k + \rho(B z^k - c)$. Then the ADMM iterates

$$
x^{k+1} \in \operatorname*{argmin}_x \Bigl\{ f(x) + \langle y^k, A x \rangle + \frac{\rho}{2}\|A x + B z^k - c\|^2 \Bigr\},
$$

$$
z^{k+1} \in \operatorname*{argmin}_z \Bigl\{ g(z) + \langle y^k, B z \rangle + \frac{\rho}{2}\|A x^{k+1} + B z - c\|^2 \Bigr\}, \qquad y^{k+1} = y^k + \rho(A x^{k+1} + B z^{k+1} - c)
$$

satisfy the exact Douglas–Rachford update $w^{k+1} = T_{\text{DR}}(w^k) = w^k - J_{\rho \partial d_1}(w^k) + J_{\rho \partial d_2}\bigl(2 J_{\rho \partial d_1}(w^k) - w^k\bigr)$ for the dual splitting problem $0 \in \partial d_1(y) + \partial d_2(y)$ with $\partial d_1$ resolved first and resolvent parameter $\gamma = \rho$. Proof follows from Moreau's identity and Fenchel conjugacy: $\operatorname{prox}_{\rho d_1}(w) = w + \rho A \hat{x}$ where $\hat{x} \in \operatorname*{argmin}_x \{f(x) + \frac{\rho}{2}\|A x + w/\rho\|^2\}$, and $\operatorname{prox}_{\rho d_2}(v) = v - \rho c + \rho B \hat{z}$ where $\hat{z} \in \operatorname*{argmin}_z \{g(z) + \frac{\rho}{2}\|B z + v/\rho - c\|^2\}$.

## Depends on

- [Douglas–Rachford splitting operator](douglas-rachford-splitting-definition.md)
- [Convergence of ADMM](../../alternating-direction-method-of-multipliers/admm-residual-and-objective-convergence.md)
- [Fenchel duality in finite dimensions](../../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-duality-in-finite-dimensions.md)

## Proof depends on

- [Douglas–Rachford splitting operator](douglas-rachford-splitting-definition.md)
- [Fenchel duality in finite dimensions](../../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-duality-in-finite-dimensions.md)
- [Moreau decomposition](../../../projections-regularization-and-variational-inequalities/moreau-decomposition/moreau-decomposition.md)

## Sources

- D. Gabay, "Applications of the method of multipliers to variational inequalities," in *Augmented Lagrangian Methods: Applications to the Numerical Solution of Boundary-Value Problems*, Studies in Mathematics and Its Applications 15:299–331, North-Holland, 1983, [doi:10.1016/s0168-2024(08)70034-1](https://doi.org/10.1016/s0168-2024(08)70034-1).
- J. Eckstein and D. P. Bertsekas, "On the Douglas–Rachford splitting method and the proximal point algorithm for maximal monotone operators," *Mathematical Programming* 55(1–3):293–318, 1992, Section 5, [doi:10.1007/BF01581204](https://doi.org/10.1007/BF01581204).
