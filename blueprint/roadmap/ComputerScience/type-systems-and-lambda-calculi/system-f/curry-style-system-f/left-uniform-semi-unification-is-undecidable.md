# Left-uniform semi-unification is undecidable

This page asks whether two-inequality semi-unification becomes decidable when it is restricted to instances whose two inequalities have the same left-hand side.

*Simple types* are built from type variables $a, b, \ldots$ by the arrow: every type variable is a simple type, and if $\sigma$ and $\tau$ are simple types, then so is $\sigma \to \tau$. A *substitution* is a map from type variables to simple types. It is extended to all simple types by $\varphi(\sigma \to \tau) = \varphi(\sigma) \to \varphi(\tau)$.

An instance of [two-inequality semi-unification](two-inequality-semi-unification.md) is a quadruple of simple types $\sigma_1, \tau_1, \sigma_2, \tau_2$, written as the two inequalities $\sigma_1 \le \tau_1$ and $\sigma_2 \le \tau_2$. Here $\sigma_1$ and $\sigma_2$ are the left-hand sides of the first and second inequality, and $\tau_1$ and $\tau_2$ are their right-hand sides. A *solution* of the instance is a substitution $\varphi$ for which there exist substitutions $\psi_1$ and $\psi_2$ with $\psi_1(\varphi(\sigma_1)) = \varphi(\tau_1)$ and $\psi_2(\varphi(\sigma_2)) = \varphi(\tau_2)$. The problem asks, given an instance, whether it has a solution. An instance is *left-uniform* when $\sigma_1 = \sigma_2$. The problem restricted to left-uniform instances asks, given a left-uniform instance, whether it has a solution. It is *undecidable* when no algorithm, given any left-uniform instance, terminates and answers correctly whether that instance has a solution.

**Theorem.** [Two-inequality semi-unification](two-inequality-semi-unification.md) remains undecidable for left-uniform
instances, in which $\sigma_1 = \sigma_2$.

## Depends on

- [Two-inequality semi-unification](two-inequality-semi-unification.md)
- [Two-inequality semi-unification is undecidable](two-inequality-semi-unification-is-undecidable.md)

## Proof depends on

- [Two-inequality semi-unification is undecidable](two-inequality-semi-unification-is-undecidable.md)

## Sources

- A. Dudenhefner, "The undecidability of System F typability and type checking for reductionists", *Proceedings of the 36th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS)*, 2021, <https://ps.uni-saarland.de/Publications/documents/Dudenhefner_2021_SystemF.pdf>: Problem 34 and Corollary 36.
