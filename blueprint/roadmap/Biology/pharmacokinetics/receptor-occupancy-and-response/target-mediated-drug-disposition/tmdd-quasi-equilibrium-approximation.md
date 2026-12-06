# Quasi-equilibrium reduction of target-mediated drug disposition

Imposing instantaneous binding equilibrium $k_{\mathrm{on}} L R = k_{\mathrm{off}} RL$ reduces the three-state basic TMDD system to a closed two-state ODE in total drug and total target via the unique nonnegative root of the binding quadratic.

**Theorem (Mager–Krzyzanski rapid-binding reduction).** In the [basic TMDD model](basic-tmdd-model-and-its-conservation-laws.md) with positive rates $k_{\mathrm{on}}, k_{\mathrm{off}}, k_{e(L)} > 0$ and $k_{\mathrm{in}}, k_{\mathrm{out}}, k_{e(RL)} > 0$, infusion rate $k_f \ge 0$, and equilibrium dissociation constant $K_D = k_{\mathrm{off}} / k_{\mathrm{on}} > 0$, enforce the rapid-binding quasi-equilibrium constraint $L R = K_D RL$ alongside the total concentrations $L_{\mathrm{tot}} = L + RL \ge 0$ and $R_{\mathrm{tot}} = R + RL \ge 0$.

**1. (Free-drug closure.)** For every $L_{\mathrm{tot}} \ge 0$ and $R_{\mathrm{tot}} \ge 0$, eliminating $RL$ and $R$ from $L + RL = L_{\mathrm{tot}}$, $R + RL = R_{\mathrm{tot}}$ and $L R = K_D RL$ gives an equation in $L$ with exactly one nonnegative solution,

$$L = \frac{1}{2}\Bigl[(L_{\mathrm{tot}} - R_{\mathrm{tot}} - K_D) + \sqrt{(L_{\mathrm{tot}} - R_{\mathrm{tot}} - K_D)^2 + 4 K_D L_{\mathrm{tot}}}\Bigr],$$

with bound complex $RL = R_{\mathrm{tot}} L / (K_D + L)$ and free target $R = R_{\mathrm{tot}} - (L_{\mathrm{tot}} - L)$.

**2. (Reduced two-state ODE.)** Substituting $RL$ and $R$ into the TMDD conservation laws yields the closed two-variable **quasi-equilibrium TMDD ODE**

$$\frac{dL_{\mathrm{tot}}}{dt} = k_f - k_{e(L)} L - \frac{k_{e(RL)} R_{\mathrm{tot}} L}{K_D + L}, \qquad \frac{dR_{\mathrm{tot}}}{dt} = k_{\mathrm{in}} - k_{\mathrm{out}} R_{\mathrm{tot}} - (k_{e(RL)} - k_{\mathrm{out}})\frac{R_{\mathrm{tot}} L}{K_D + L}.$$

**Proof sketch.** Substituting $R = R_{\mathrm{tot}} - RL$ into $L R = K_D RL$ gives $RL = R_{\mathrm{tot}} L / (K_D + L)$ (valid since $K_D > 0$ and $L \ge 0$). Inserting this into $L + RL = L_{\mathrm{tot}}$ and multiplying by $K_D + L > 0$ produces the quadratic

$$L^2 - (L_{\mathrm{tot}} - R_{\mathrm{tot}} - K_D) L - K_D L_{\mathrm{tot}} = 0.$$

Since the constant term $-K_D L_{\mathrm{tot}} \le 0$, the discriminant is at least $(L_{\mathrm{tot}} - R_{\mathrm{tot}} - K_D)^2$ and the positive-sign root is the unique nonnegative root (vanishing iff $L_{\mathrm{tot}} = 0$). Direct substitution of $R = R_{\mathrm{tot}} - RL$ into the conservation laws of the basic TMDD model gives the reduced ODE pair.

## Expansion

Derived from the closure by short algebra, and not stated in the source: the triple $(L, R, RL)$ solving the algebraic system with $L, R, RL \ge 0$ is unique, and the free target is also $R = K_D R_{\mathrm{tot}} / (K_D + L)$.

## Depends on

- [Basic TMDD model and its conservation laws](basic-tmdd-model-and-its-conservation-laws.md)

## Proof depends on

- [Basic TMDD model and its conservation laws](basic-tmdd-model-and-its-conservation-laws.md)

## Sources

- D. E. Mager and W. Krzyzanski, "Quasi-equilibrium pharmacokinetic model for drugs exhibiting target-mediated drug disposition", *Pharmaceutical Research* 22(10) (2005), 1589–1596 (quasi-equilibrium TMDD reduction), <https://doi.org/10.1007/s11095-005-6650-0>.
- L. Gibiansky, E. Gibiansky, T. Kakkar, and P. Ma, "Approximations of the target-mediated drug disposition model and identifiability of model parameters", *Journal of Pharmacokinetics and Pharmacodynamics* 35(5) (2008), 573–591, <https://doi.org/10.1007/s10928-008-9102-8>.
