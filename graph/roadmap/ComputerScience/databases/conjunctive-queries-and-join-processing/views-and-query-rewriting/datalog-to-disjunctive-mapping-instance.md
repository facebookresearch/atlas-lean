# The disjunctive mapping instance associated with a datalog rewriting instance

Let $\mathcal P$ be a finite relational signature with positive arities. Let $Q$ be a Boolean conjunctive query over $\mathcal P$, written as the existential closure of a finite conjunction $A$ of relational atoms. Let $\mathcal R=\{R_1,\ldots,R_n\}$ be a finite set of constant-free datalog rules over $\mathcal P$. Write each rule as $R_i:B_i\to H_i$, where $B_i$ is a nonempty finite conjunction of atoms and $H_i$ is one atom whose variables all occur in $B_i$. Rule variables are universally quantified. For $1\le i\le n$, let $\vec x_i$ list the distinct variables of $H_i$ in a fixed order.

Take $\mathcal S=\mathcal P\cup\{T\}$, where $T$ is a fresh unary predicate. The target signature $\mathcal T$ consists of a fresh same-arity copy $\widehat p$ of each $p\in\mathcal S$ and a fresh predicate $p_{R_i}$ of arity $|\vec x_i|$ for each rule. All these target predicates are distinct and outside $\mathcal S$. A hat on an atom or conjunction changes only its predicate symbols. For a conjunction $C$ over $\mathcal P$, put $G(C)=\bigwedge_{t\in\operatorname{terms}(C)}\widehat T(t)$, where $\operatorname{terms}(C)$ contains each variable or constant occurring in $C$ once. An empty conjunction is true.

The associated instance is $(\mathcal Q_{Q,\mathcal R},\mathcal M_{Q,\mathcal R})$. Its target UCQ has as disjuncts the existential closures of $\widehat A\land G(A)$ and, for each $1\le i\le n$, of $\widehat B_i\land p_{R_i}(\vec x_i)\land G(B_i)$. Its mapping contains the copy rule $p(\vec z)\to\widehat p(\vec z)$ for every $p\in\mathcal S$, with $\vec z$ a tuple of distinct variables of the arity of $p$. It also contains, for each $1\le i\le n$, the rule

$$
\left(\bigwedge_{x\in\vec x_i}T(x)\right)\to p_{R_i}(\vec x_i)\lor\widehat H_i.
$$

## Depends on

- [Disjunctive mappings and UCQ rewritings over the source](disjunctive-mappings-and-source-rewritings.md)

## Proof depends on

None.

## Sources

- Michel Leclère, Marie-Laure Mugnier and Guillaume Pérution-Kihli, “Query Rewriting with Disjunctive Existential Rules and Mappings,” Proceedings of the 20th International Conference on Principles of Knowledge Representation and Reasoning (KR 2023), pp. 429–439, 2023, doi:10.24963/kr.2023/42; arXiv:2306.05973v1, Appendix C, “Definition of the reduction” in the proof of Section 5, Theorem 6.
