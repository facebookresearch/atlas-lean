# Multiplier pair of Boolean conjunctive queries

Fix a finite relational schema $\Sigma$ whose signature contains relation symbols and constant symbols, including two distinguished constants $\mathfrak{m}$ and $\mathfrak{v}$. A *database* (or *structure*) $D$ over $\Sigma$ is a finite relational structure with finite domain $V_D$, interpreting each $k$-ary relation symbol $R$ of $\Sigma$ as a subset $R^D \subseteq V_D^k$ and each constant symbol $a$ of $\Sigma$ as an element $a^D \in V_D$. The database $D$ is *non-trivial* if $\mathfrak{m}^D \ne \mathfrak{v}^D$.

A *Boolean conjunctive query* (possibly with inequalities) $\psi$ over $\Sigma$ is a finite conjunction of relational atoms $R(t_1, \dots, t_k)$ and inequality atoms $t \ne t'$, where each term $t_i, t, t'$ is a variable or a constant symbol of $\Sigma$, all variables are existentially quantified, and every variable occurring in $\psi$ appears in at least one relational atom of $\psi$. Writing $\mathrm{Var}(\psi)$ for the finite set of variables appearing in $\psi$, a *homomorphism* from $\psi$ to $D$ is a map $h : \mathrm{Var}(\psi) \to V_D$, extended to constants of $\Sigma$ by $h(a) = a^D$, such that $(h(t_1), \dots, h(t_k)) \in R^D$ for every relational atom $R(t_1, \dots, t_k)$ of $\psi$ and $h(t) \ne h(t')$ for every inequality atom $t \ne t'$ of $\psi$. Let $\mathrm{Hom}(\psi, D)$ be the set of all such homomorphisms; under bag-set semantics the value of $\psi$ on $D$ is the natural number

$$
\psi(D) = |\mathrm{Hom}(\psi, D)|.
$$

Given two Boolean conjunctive queries $\rho$ and $\rho'$ over $\Sigma$, their *disjoint conjunction* $\rho \mathbin{\bar{\wedge}} \rho'$ is the Boolean conjunctive query formed by renaming the variables of $\rho'$ so that $\mathrm{Var}(\rho)$ and $\mathrm{Var}(\rho')$ are disjoint and taking the conjunction of all atoms of $\rho$ and of the renamed $\rho'$.

For a positive rational number $q \in \mathbb{Q}_{>0}$, an ordered pair $(\varrho_s, \varrho_b)$ of Boolean conjunctive queries over $\Sigma$ (each with or without inequalities) *multiplies by $q$* if both of the following conditions hold:

1. There exists a non-trivial database $D$ over $\Sigma$ such that $\varrho_s(D) = q\,\varrho_b(D)$ in $\mathbb{Q}$ and $\varrho_s(D) \ne 0$.
2. For every non-trivial database $D$ over $\Sigma$, $\varrho_s(D) \le q\,\varrho_b(D)$ in $\mathbb{Q}$.

## Depends on

- [Conjunctive queries with inequalities](../conjunctive-queries-with-inequalities.md)
- [Bag semantics of CQs: bag containment and bag equivalence](../bag-semantics-of-cqs-bag-containment-and-bag-equivalence.md)

## Proof depends on

None.

## Sources

- Jerzy Marcinkowski and Mateusz Orda, "Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability", *Proceedings of the ACM on Management of Data* 2(2) (PODS 2024), Article 103, pp. 1–24, 2024, <https://doi.org/10.1145/3651604> (not read; unverified); read as arXiv:2503.18003v1, <https://arxiv.org/abs/2503.18003v1>, whose numbering and pagination are used: Section 1.2 (non-trivial database, p. 3), Section 2.1 (structures, Boolean conjunctive queries with inequalities, and homomorphism counts, pp. 5–6), Section 2.2 (disjoint conjunction, p. 6), and Section 3, Definition 3 (multiplying by a positive rational, p. 7).
