# Bag containment with one inequality is undecidable

No algorithm decides, given a Boolean conjunctive query without inequalities and a Boolean conjunctive query with at most one inequality, whether the first has at most as many homomorphisms as the second into every finite relational database interpreting two designated constants as distinct elements.

**Setting.** As in [bag containment up to a constant factor](../bag-containment-up-to-a-constant-factor.md), databases are finite relational structures over a finite relational schema with relation symbols and constant symbols, including two distinguished constants $\mathfrak{m}$ and $\mathfrak{v}$; a database $D$ is *non-trivial* if $\mathfrak{m}^D \ne \mathfrak{v}^D$. A Boolean conjunctive query $\psi$, possibly containing inequality atoms $t \ne t'$ between variables or constants (with every variable occurring in at least one relational atom), has bag-set value $\psi(D) = |\mathrm{Hom}(\psi, D)|$, where homomorphisms fix constants, preserve relational atoms, and interpret $\ne$ as $(V_D \times V_D) \setminus \{(s, s) : s \in V_D\}$.

**Theorem (Marcinkowski and Orda).** The following decision problem is undecidable: given a finite relational schema $\Sigma$ containing $\mathfrak{m}$ and $\mathfrak{v}$ and Boolean conjunctive queries $\psi_s$ without inequalities and $\psi_b$ with at most one inequality over $\Sigma$, does $\psi_s(D) \le \psi_b(D)$ hold for every non-trivial database $D$ over $\Sigma$?

## Remarks

The source's claims beyond the statement above. Adding the atom $\mathfrak{m} \ne \mathfrak{v}$ to $\psi_s$ enforces non-triviality, so bag containment of Boolean conjunctive queries over all finite databases is already undecidable when each query contains at most one inequality (Section 1.2, p. 4, following Theorem 3); the paper contrasts this bound with an earlier undecidability result requiring $59^{10}$ inequalities per query (Sections 1.1–1.2, pp. 3–4, citing Jayram, Kolaitis and Vee, PODS 2006 (not read; unverified)). In the opposite direction, when $\psi_s$ may contain any finite number of inequalities and $\psi_b$ contains none, bag containment over all databases is decidable if and only if bag containment of inequality-free conjunctive queries is decidable (Theorem 5, Section 1.2, p. 4, and Section 5, pp. 17–19).

## Depends on

- [Conjunctive queries with inequalities](../conjunctive-queries-with-inequalities.md)
- [Bag semantics of CQs: bag containment and bag equivalence](../bag-semantics-of-cqs-bag-containment-and-bag-equivalence.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bag containment of Boolean conjunctive queries up to a constant factor is undecidable](../bag-containment-up-to-a-constant-factor.md)
- [Homomorphism count of a disjoint conjunction](homomorphism-count-of-disjoint-conjunction.md)
- [Integer multiplier pair with one inequality](integer-multiplier-pair-with-one-inequality.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, "Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability", *Proceedings of the ACM on Management of Data* 2(2) (PODS 2024), Article 103, pp. 1–24, 2024, <https://doi.org/10.1145/3651604> (not read; unverified); read as arXiv:2503.18003v1, <https://arxiv.org/abs/2503.18003v1>, whose numbering and pagination are used: Section 1.2, Theorem 3 (p. 4), Section 1.2, Theorem 5 (p. 4) and Section 5 (pp. 17–19), Section 2.1 (pp. 5–6), and Section 3 (reduction from Theorem 1 to Theorem 3, pp. 6–11).
