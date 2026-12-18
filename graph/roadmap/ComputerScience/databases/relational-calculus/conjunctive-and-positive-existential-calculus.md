# Conjunctive calculus and positive existential calculus

Fix a database schema $\mathbf{R}$ together with disjoint countably infinite sets $\mathbf{var}$ of variables and $\mathbf{dom}$ of constants.

A conjunctive calculus formula over $\mathbf{R}$ is built inductively from:

- relational atoms $R(u)$ where $R \in \mathbf{R}$ and $u$ is a free tuple of arity $\mathrm{arity}(R)$, together with the empty conjunction $\top$ (always satisfied) for zero-body constant queries as used in the normal form below;
- binary conjunctions $(\varphi \wedge \psi)$;
- existential quantifications $\exists x\, \varphi$ for $x \in \mathbf{var}$.

Free occurrences of variables and the set $\mathrm{free}(\varphi)$ are defined as in first-order logic. A conjunctive calculus query over $\mathbf{R}$ has the form $\{e_1, \dots, e_m \mid \varphi\}$ (or $\{\langle e_1, \dots, e_m \rangle : A_1 \dots A_m \mid \varphi\}$ in the named perspective), where $\varphi$ is a conjunctive calculus formula, $e_1, \dots, e_m \in \mathbf{var} \cup \mathbf{dom}$, and the set of variables occurring in $\langle e_1, \dots, e_m \rangle$ equals $\mathrm{free}(\varphi)$. For a finite instance $I$ over $\mathbf{R}$ and a valuation $\nu : \mathrm{free}(\varphi) \to \mathbf{dom}$, satisfaction $I \models \varphi[\nu]$ is defined by Tarski semantics with existential witnesses ranging over $\mathbf{dom}$, and the answer is $q(I) = \{\nu(\langle e_1, \dots, e_m \rangle) \mid I \models \varphi[\nu]\}$. A conjunctive calculus query $\{u \mid \varphi\}$ is in normal form when $\varphi$ has the form $\exists x_1, \dots, x_k\, (R_1(u_1) \wedge \dots \wedge R_n(u_n))$ with $k \ge 0$ and $n \ge 0$.

For a relational calculus query $q = \{e_1, \dots, e_m \mid \varphi\}$ over $\mathbf{R}$ and a finite instance $I$ over $\mathbf{R}$, let $\mathrm{adom}(q)$ denote the set of constants occurring in $\varphi$ or in the output tuple $\langle e_1, \dots, e_m \rangle$, let $\mathrm{adom}(I)$ denote the set of constants occurring in $I$, and write $\mathrm{adom}(q, I) = \mathrm{adom}(q) \cup \mathrm{adom}(I)$. For any admissible domain $d \subseteq \mathbf{dom}$ satisfying $\mathrm{adom}(q, I) \subseteq d$, the relativized image $q_d(I)$ evaluates free and quantified variables over $d$; for an arbitrary subset $d \subseteq \mathbf{dom}$, relativized evaluation is extended by adjoining $\mathrm{adom}(q, I)$ via $q_d(I) = q_{d \cup \mathrm{adom}(q, I)}(I)$ (see [relative image](relative-image.md)). A relational calculus query $q$ is [domain independent](domain-independent.md) if for every finite instance $I$ over $\mathbf{R}$, $q_d(I) = q_{d'}(I)$ for all admissible domains $d, d' \subseteq \mathbf{dom}$ containing $\mathrm{adom}(q, I)$ (equivalently, for all subsets $d, d' \subseteq \mathbf{dom}$ under the relativized extension above; see [domain independence on containing domains](domain-independent-iff.md)).

A positive existential relational calculus query over $\mathbf{R}$ is a domain-independent relational calculus query $q = \{e_1, \dots, e_m \mid \varphi\}$ over $\mathbf{R}$, possibly using equality atoms $e = e'$ ($e, e' \in \mathbf{var} \cup \mathbf{dom}$), whose only logical connectives are $\wedge$, $\vee$ and $\exists$ (no negation $\neg$ and no universal quantifier $\forall$). Because $q$ is domain independent, its natural interpretation $q_{\mathbf{dom}}(I)$ coincides with its active-domain interpretation $q_{\mathrm{adom}(q, I)}(I)$ on every finite instance $I$ over $\mathbf{R}$. Such a query is [safe range](safe-range.md) when its [range-restriction](range-restriction.md) analysis succeeds, requiring every existentially quantified variable to be range restricted within its quantified subformula and the resulting restricted set to equal $\mathrm{free}(\varphi)$.

## Depends on

- [Relational calculus and domain independence](relational-calculus-and-domain-independence.md)
- [Relative Image](relative-image.md)
- [Domain Independent](domain-independent.md)
- [Domain Independent iff](domain-independent-iff.md)
- [Range Restriction](range-restriction.md)
- [Safe Range](safe-range.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Section 4.2 Definitions 4.2.6 and 4.2.7 (pp. 45-46), Exercise 4.1 (p. 65) with query (4.9) (p. 38), Section 5.3 relativized semantics and Definition 5.3.7 (pp. 74-79), and Section 5.4 Algorithm 5.4.3 (pp. 84-85) and positive existential queries (p. 91).
