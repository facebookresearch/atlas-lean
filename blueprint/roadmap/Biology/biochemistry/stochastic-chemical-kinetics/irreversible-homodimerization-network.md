# Irreversible homodimerization reaction network

Irreversible homodimerization $2A \to B$ is a single-reaction nonlinear mass-action network whose deterministic continuum ODE and discrete chemical master equation diverge sharply at low copy number while reconciling in the Kurtz large-volume scaling limit.

**Definition.** Fix a positive rate constant $k > 0$ and system volume $V > 0$. The **irreversible homodimerization network** has species set $S = \{A, B\}$ and one reaction $2A \to B$ with source complex $(2, 0)$, product complex $(0, 1)$, and stoichiometric vector $\zeta = (-2, 1)$.

1. **Deterministic mass-action model:** For initial concentrations $c_A(0) = c_0 \ge 0$ and $c_B(0) = b_0 \ge 0$ (writing $c_A(t) = [A]$ and $c_B(t) = [B]$), the deterministic concentrations solve

$$\frac{dc_A}{dt} = -2 k c_A^2, \qquad \frac{dc_B}{dt} = k c_A^2 \qquad (t \ge 0).$$

*Remark:* Summing the two equations yields the linear conservation invariant $c_A(t) + 2 c_B(t) = c_0 + 2 b_0$.

2. **Discrete stochastic model (CME):** Let $N_A(t) \in \mathbb{N}$ be the copy number of $A$ at time $t \ge 0$ starting from $N_A(0) = n_0 \in \mathbb{N}$ (with stoichiometric invariant $N_A(t) + 2 N_B(t) = n_0 + 2 N_B(0)$). Each reaction firing shifts $n \mapsto n - 2$ ($n \ge 2$). Under the **combinatorial pair-rate convention** with pair parameter $c_V > 0$, the propensity is

$$a(n) = c_V \binom{n}{2} = \frac{c_V}{2}\, n(n - 1) \qquad (n \in \mathbb{N}),$$

which vanishes identically at $n = 0$ and $n = 1$. Matching the macroscopic flux $k c_A^2$ in the volume-scaled falling-factorial convention sets $c_V = 2 k / V$, giving $\lambda^V(n) = (k / V)\, n(n - 1) = (2 k / V) \binom{n}{2}$; taking instead $c_V = k / V$ gives $a_V(n) = k n(n-1)/(2 V)$ (at $V = 1$, $a(n) = k n(n-1)/2$), whose large-volume deterministic limit has rate constant $k/2$ in place of $k$ (so $\dot{c}_A = -k c_A^2$).

## Depends on

- [Chemical master equation for stochastic reaction networks](chemical-master-equation.md)
- [Stochastic mass-action propensity at system size N](../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/mass-action-propensity.md)
- [Mass-action vector field](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

None.

## Sources

- D. J. Higham, "Modeling and Simulating Chemical Reactions", *SIAM Review* 50(2) (2008), 347–368, Sec. 3 (homodimerization propensity $c_j X(X-1)/2$) and Sec. 7, Eqs. (15)–(16) (factor-of-$2$ relation between stochastic pair constant and macroscopic rate constant). <https://doi.org/10.1137/060666457>
- D. F. Anderson and T. G. Kurtz, *Stochastic Analysis of Biochemical Systems*, Springer (2015), Ch. 1, §1.1 (stochastic and deterministic mass-action kinetics). <https://doi.org/10.1007/978-3-319-16895-1>
- D. T. Gillespie, "Stochastic Simulation of Chemical Kinetics", *Annual Review of Physical Chemistry* 58 (2007), 35–55, Sec. 2. <https://doi.org/10.1146/annurev.physchem.58.032806.104637>
