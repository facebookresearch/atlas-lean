# Inductive sequence interpolants for infeasible paths

An inductive sequence interpolant for an infeasible finite program trace is a tuple of over-approximating state formulas along the trace that starts above the initial condition, propagates inductively across each transition, contradicts the error condition, and uses only symbols shared between prefix and suffix.

Fix a first-order theory $\mathcal{T}$ enjoying [Craig interpolation](../../../../Logic/proof-theory/craig-interpolation-for-first-order-logic.md) (such as [propositional logic](../../../../Logic/propositional-logic/craig-interpolation/exists-interpolant.md), quantifier-free equality with uninterpreted functions, or quantifier-free linear rational arithmetic). Let $x_0, x_1, \dots, x_n$ ($n \ge 1$) be disjoint renamed copies of the program state variables at steps $0, 1, \dots, n$, and suppose a finite path formula

$$
\phi_0(x_0) \land \bigwedge_{i=1}^n \rho_i(x_{i-1}, x_i) \land \psi_{\mathrm{err}}(x_n)
$$

is unsatisfiable modulo $\mathcal{T}$.

An *inductive sequence interpolant* (or *path interpolant*) for $(\phi_0, \rho_1, \dots, \rho_n, \psi_{\mathrm{err}})$ is a tuple of formulas $(\hat\phi_0, \hat\phi_1, \dots, \hat\phi_n)$ over $\mathcal{T}$ satisfying:

1. **Initiation:** $\phi_0(x_0) \models_{\mathcal{T}} \hat\phi_0(x_0)$;
2. **Step inductiveness:** for every $i \in \{1, \dots, n\}$, $\hat\phi_{i-1}(x_{i-1}) \land \rho_i(x_{i-1}, x_i) \models_{\mathcal{T}} \hat\phi_i(x_i)$;
3. **Error refutation:** $\hat\phi_n(x_n) \land \psi_{\mathrm{err}}(x_n) \models_{\mathcal{T}} \bot$;
4. **Shared vocabulary:** for every $i \in \{0, \dots, n\}$, every non-logical symbol occurring in $\hat\phi_i$ occurs both in the prefix $\{\phi_0, \rho_1, \dots, \rho_i\}$ and in the suffix $\{\rho_{i+1}, \dots, \rho_n, \psi_{\mathrm{err}}\}$ (so among the renamed state variables, $\hat\phi_i$ mentions only current-state variables $x_i$, along with any theory or uninterpreted symbols common to both sides).

**Remark.** Whenever $\mathcal{T}$ admits binary Craig interpolation, an inductive sequence interpolant exists for every infeasible finite path formula by iteratively interpolating $\hat\phi_{i-1} \land \rho_i$ against the remaining suffix $\bigwedge_{j=i+1}^n \rho_j \land \psi_{\mathrm{err}}$.

## Depends on

- [Craig interpolation, semantic form](../../../../Logic/propositional-logic/craig-interpolation/exists-interpolant.md)
- [Craig interpolation for first-order logic](../../../../Logic/proof-theory/craig-interpolation-for-first-order-logic.md)

## Proof depends on

- [Craig interpolation for first-order logic](../../../../Logic/proof-theory/craig-interpolation-for-first-order-logic.md)

## Sources

- T. A. Henzinger, R. Jhala, R. Majumdar, and K. L. McMillan, "Abstractions from proofs", *Proceedings of the 31st ACM POPL*, 2004, pp. 232–244, Section 3, <https://doi.org/10.1145/964001.964021>
- K. L. McMillan, "Lazy abstraction with interpolants", *CAV 2006*, LNCS 4144, Springer, 2006, pp. 123–136, Section 2, <https://doi.org/10.1007/11817963_14>
