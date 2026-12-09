# Installability is polynomial without conflicts or without alternatives

The hardness of installability needs both conflicts and alternatives in dependencies: without conflicts, or without alternatives, installability is decidable in polynomial time via propositional encodings into dual-Horn clauses and 2-SAT respectively.

**Theorem.** Let $R = (P, D, C)$ be a finite repository and $\pi \in P$.

1. If $C = \emptyset$, installability of $\pi$ is decidable in polynomial time.
2. If every dependency has at most one member ($|d| \le 1$ for all $\rho \in P$ and $d \in D(\rho)$), installability of $\pi$ is decidable in polynomial time.

**Proof.** Introduce a Boolean variable $X_\rho$ for each package and the clauses: $X_\pi$; for each $\rho$ and $d \in D(\rho)$, the clause $\neg X_\rho \vee \bigvee_{\sigma \in d} X_\sigma$ (which is $\neg X_\rho$ if $d = \emptyset$); and for each conflicting pair $(\rho, \sigma) \in C$, the clause $\neg X_\rho \vee \neg X_\sigma$. Satisfying assignments correspond to healthy installations containing $\pi$ (take $I = \{\rho : X_\rho \text{ true}\}$).

1. When $C = \emptyset$, every clause has at most one negative literal (a dual-Horn clause), and satisfiability of dual-Horn formulas is decidable in polynomial time (Abate et al., Section 2.1, Theorem 2, reprint p. 6).
2. When $|d| \le 1$ for all $\rho$ and $d \in D(\rho)$, every clause has at most two literals, and 2-SAT is decidable in polynomial time. $\square$

**Remark.** In the concrete models the source treats, version constraints and multiple versions of a unit also create alternatives, which is why its second case additionally excludes features and multiple versions; in the abstract repository model those are already compiled into $D$ and $C$, and the condition $|d| \le 1$ is what the proof uses.

## Depends on

- [Package repositories, healthy installations and installability](healthy-installation-and-installability.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [2-SAT is in P](../../../TheoryOfComputation/polynomial-time-problems/2-satisfiability/two-sat-in-p.md)
- [Package repositories, healthy installations and installability](healthy-installation-and-installability.md)

## Sources

- Pietro Abate, Roberto Di Cosmo, Ralf Treinen and Stefano Zacchiroli, "Dependency solving: A separate concern in component evolution management", *Journal of Systems and Software* 85(10):2228–2240, 2012, [source text](https://doi.org/10.1016/j.jss.2012.02.018); read in the authors' version reprinted in Stefano Zacchiroli, *Large-scale Modeling, Analysis, and Preservation of Free and Open Source Software*, Habilitation à diriger des recherches, Université Paris Diderot, defended 27 November 2017, [source text](http://upsilon.cc/zack/research/publications/hdr-thesis.pdf): Section 2.1, Theorem 2 (installability in an empty environment is in PTIME when the model has no conflicts, or has no disjunctive dependencies or features and no multiple versions) and its proof via the propositional encoding into unary/binary clauses and dual-Horn clauses (reprint p. 6, thesis PDF p. 155).
- Fabio Mancinelli, Jaap Boender, Roberto Di Cosmo, Jérôme Vouillon, Berke Durak, Xavier Leroy and Ralf Treinen, "Managing the Complexity of Large Free and Open Source Package-Based Software Distributions", in *Proceedings of the 21st IEEE/ACM International Conference on Automated Software Engineering (ASE 2006)*, pp. 199–208, [source text](https://doi.org/10.1109/ASE.2006.49); authors' copy [source text](https://xavierleroy.org/publi/edos-ase06.pdf): Definitions 2–4, pp. 202–203.
