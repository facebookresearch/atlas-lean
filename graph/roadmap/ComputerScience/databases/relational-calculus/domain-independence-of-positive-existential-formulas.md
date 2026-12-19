# Domain independence and safe-range form of positive existential calculus queries

Fix a database schema $\mathbf{R}$ with countably infinite domain $\mathbf{dom}$, and consider relational calculus queries $q = \{e_1, \dots, e_n \mid \varphi\}$ over $\mathbf{R}$, possibly with equality atoms, whose only logical connectives are $\wedge$, $\vee$ and $\exists$.

1. Such a query need not be domain independent: over a schema containing a binary relation name $R$, the query $\{x, y, z \mid R(x, y) \vee R(y, z)\}$ is not domain independent and produces an infinite image over $\mathbf{dom}$ on every finite instance in which $R$ is nonempty.
2. Whether such a query $q$ is domain independent is decidable. Whenever $q$ is domain independent, it is equivalent to a [safe-range](safe-range.md) query of the form $\{e_1, \dots, e_n \mid \psi_1 \vee \dots \vee \psi_m\}$ ($m \ge 1$) using only $\wedge$, $\vee$ and $\exists$ (possibly with equality atoms), where each $\psi_j$ is a conjunctive calculus formula (possibly with equality atoms) whose free variables equal the set of variables occurring in $e_1, \dots, e_n$ and in which every free variable and every existentially quantified variable (within its quantified subformula) is [range restricted](range-restriction.md).

## Depends on

- [Relational calculus and domain independence](relational-calculus-and-domain-independence.md)
- [Conjunctive calculus and positive existential calculus](conjunctive-and-positive-existential-calculus.md)
- [Range Restriction](range-restriction.md)
- [Safe Range](safe-range.md)

## Proof depends on

- [Relational calculus](domain-independent-of-safe-range.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Section 4.5 Example 4.5.3 (p. 64), Section 5.4 Algorithm 5.4.3 (pp. 84-85) and positive existential queries (p. 91), and Exercise 5.16(a)-(b) (pp. 99-100).
