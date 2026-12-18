# Conjunctive calculus and positive existential calculus

Fix a database schema $\mathbf{R}$ together with disjoint countably infinite sets $\mathbf{var}$ of variables and $\mathbf{dom}$ of constants.

A conjunctive calculus formula over $\mathbf{R}$ is built inductively from:

- relational atoms $R(u)$ where $R \in \mathbf{R}$ and $u$ is a free tuple of arity $\mathrm{arity}(R)$, together with the empty conjunction $\top$ (always satisfied) for zero-body constant queries as used in the normal form below;
- binary conjunctions $(\varphi \wedge \psi)$;
- existential quantifications $\exists x\, \varphi$ for $x \in \mathbf{var}$.

Free occurrences of variables and the set $\mathrm{free}(\varphi)$ are defined as in first-order logic. A conjunctive calculus query over $\mathbf{R}$ has the form $\{e_1, \dots, e_m \mid \varphi\}$ (or $\{\langle e_1, \dots, e_m \rangle : A_1 \dots A_m \mid \varphi\}$ in the named perspective), where $\varphi$ is a conjunctive calculus formula, $e_1, \dots, e_m \in \mathbf{var} \cup \mathbf{dom}$, and the set of variables occurring in $\langle e_1, \dots, e_m \rangle$ equals $\mathrm{free}(\varphi)$. For a finite instance $I$ over $\mathbf{R}$ and a valuation $\nu : \mathrm{free}(\varphi) \to \mathbf{dom}$, satisfaction $I \models \varphi[\nu]$ is defined by Tarski semantics with existential witnesses ranging over $\mathbf{dom}$, and the answer is $q(I) = \{\nu(\langle e_1, \dots, e_m \rangle) \mid I \models \varphi[\nu]\}$. A conjunctive calculus query $\{u \mid \varphi\}$ is in normal form when $\varphi$ has the form $\exists x_1, \dots, x_k\, (R_1(u_1) \wedge \dots \wedge R_n(u_n))$ with $k \ge 0$ and $n \ge 0$.

A positive existential relational calculus query over $\mathbf{R}$ is a domain-independent relational calculus query $q = \{e_1, \dots, e_m \mid \varphi\}$ over $\mathbf{R}$, possibly using equality atoms $e = e'$ ($e, e' \in \mathbf{var} \cup \mathbf{dom}$), whose only logical connectives are $\wedge$, $\vee$ and $\exists$ (no negation $\neg$ and no universal quantifier $\forall$). Because $q$ is domain independent, for every finite instance $I$ over $\mathbf{R}$ and all subsets $d, d' \subseteq \mathbf{dom}$, $q_d(I) = q_{d'}(I)$, so its natural interpretation $q_{\mathbf{dom}}(I)$ coincides with its active-domain interpretation $q_{\mathrm{adom}(q, I)}(I)$.

## Depends on

- [Relational calculus and domain independence](relational-calculus-and-domain-independence.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Section 4.2 Definitions 4.2.6 and 4.2.7 (pp. 45-46), Exercise 4.1 (p. 65) with query (4.9) (p. 38), Section 5.3 Definition 5.3.7 (pp. 74-79), and Section 5.4 (p. 91).
