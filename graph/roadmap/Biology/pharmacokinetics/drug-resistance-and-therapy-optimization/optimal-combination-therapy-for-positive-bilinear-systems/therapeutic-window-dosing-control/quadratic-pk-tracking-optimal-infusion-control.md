# Linear-quadratic optimal infusion control for one-compartment PK

Minimizing a finite-horizon quadratic cost penalizing deviations from a target plasma concentration and infusion effort subject to one-compartment linear pharmacokinetics yields a unique affine state-feedback infusion law determined by a scalar differential Riccati equation.

**Theorem.** Fix horizon $T > 0$, positive parameters $k, V, q, r > 0$, terminal penalty $q_T \ge 0$, target concentration $C_{\mathrm{target}} > 0$, and initial concentration $C_0 \ge 0$. Minimize the quadratic objective

$$J(u) = \frac{1}{2}\,q_T\,\bigl(C(T) - C_{\mathrm{target}}\bigr)^2 + \frac{1}{2} \int_0^T \Bigl(q\,\bigl(C(t) - C_{\mathrm{target}}\bigr)^2 + r\,u(t)^2\Bigr)\,dt$$

over controls $u \in L^2([0, T]; \mathbb{R})$ subject to $\dot{C}(t) = -k C(t) + u(t)/V$, $C(0) = C_0$. Then there exists a unique global minimizer $u^* \in C^1([0, T])$, given in feedback-plus-feedforward form by

$$u^*(t) = -\frac{1}{r V}\bigl(P(t)\,C^*(t) + s(t)\bigr),$$

where $P \in C^1([0, T]; [0, \infty))$ and $s \in C^1([0, T]; \mathbb{R})$ uniquely solve the backward scalar Riccati and tracking ODEs

$$\dot{P} = 2 k P + \frac{1}{r V^2}\,P^2 - q, \quad P(T) = q_T; \qquad \dot{s} = \Bigl(k + \frac{P}{r V^2}\Bigr) s + q C_{\mathrm{target}}, \quad s(T) = -q_T C_{\mathrm{target}}.$$

## Expansion

This finite-horizon linear-quadratic optimal dosing theorem needs three reusable optimal-control prerequisites before direct proof: (1) strict convexity and coercivity of $J$ on $L^2([0, T])$ via the bounded affine state map $u \mapsto C$, yielding unique existence; (2) global existence and nonnegativity of the backward scalar Riccati solution $P(t)$ on $[0, T]$ (avoiding finite-time blow-up via the positive-definite Hamiltonian flow); and (3) the Pontryagin / Hamilton–Jacobi–Bellman completion-of-squares verification identity proving $u^*$ attains the unique global minimum.

## Depends on

- [Drug concentration under a supply schedule](../../../compartmental-models/one-compartment-linear-pharmacokinetics/drug-concentration.md)

## Proof depends on

- [Duhamel's formula (variation of constants)](../../../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md)

## Sources

- G. W. Swan, *Applications of Optimal Control Theory in Biomedicine*, Marcel Dekker (1984), Chapter 2 (linear-quadratic optimal drug infusion control), <https://www.worldcat.org/oclc/10275126>.
- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer (1998), Chapter 8 (finite-horizon linear-quadratic regulator and differential Riccati equation), <https://doi.org/10.1007/978-1-4612-0577-7>.
