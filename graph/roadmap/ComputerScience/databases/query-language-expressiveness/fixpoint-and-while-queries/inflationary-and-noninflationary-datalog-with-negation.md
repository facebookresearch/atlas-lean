# Inflationary and noninflationary Datalog with negation

A $\mathrm{datalog}^\neg$ *rule* is an expression $A \leftarrow L_1, \dots, L_n$, where $A$ is an atom and each $L_i$ is either an atom (a *positive* literal) or a negated atom $\neg B$ (a *negative* literal). Rules are evaluated under the active-domain semantics, so they are not required to be range restricted. A $\mathrm{datalog}^\neg$ *program* $P$ is a nonempty finite set of such rules. Its schema $\mathrm{sch}(P)$ consists of the relations it involves; the *idb* relations are those occurring in heads of rules, and the *edb* relations are the others.

Let $K$ be an instance over $\mathrm{sch}(P)$. An *instantiation* of a rule is obtained by applying a valuation that maps each of its variables into $\mathrm{adom}(P, K)$, the set of constants of $P$ and $K$. A fact $A'$ is an *immediate consequence* for $K$ and $P$ if $A' \in K(R)$ for some edb relation $R$, or if $A' \leftarrow L'_1, \dots, L'_n$ is an instantiation of a rule of $P$ such that each positive $L'_i$ is a fact of $K$ and, for each negative $L'_i = \neg A'_i$, the fact $A'_i$ is not in $K$.

- **Inflationary semantics** ($\mathrm{datalog}^\neg$). Let $\Gamma_P(K) = K \cup \{A \mid A \text{ is an immediate consequence for } K \text{ and } P\}$. For an instance $I$ over the edb relations, $\Gamma_P(I) \subseteq \Gamma_P^2(I) \subseteq \Gamma_P^3(I) \subseteq \cdots$, and this sequence reaches a fixpoint $\Gamma_P^\infty(I)$ after finitely many steps, each step being a *stage*. The restriction of $\Gamma_P^\infty(I)$ to the idb relations, or to a designated subset of them, is the *image* (or answer) of $P$ on $I$.
- **Noninflationary semantics** ($\mathrm{datalog}^{\neg\neg}$). Rules may also have a negated atom $\neg A$ as head, which is read as the deletion of $A$. One firing of the rules adds the positive facts inferred and removes each fact $A$ for which $\neg A$ is inferred, unless $A$ is also inferred in the same firing. The firings are repeated from the input instance; the image is read from the fixpoint when one is reached, and no fixpoint need be reached.

## Depends on

- [Datalog programs and the immediate consequence operator](../../datalog/datalog-programs-and-the-immediate-consequence-operator.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Section 14.3, pp. 355–358 (rules, programs, the immediate consequence operator and the inflationary semantics, pp. 356–357; the noninflationary semantics with deletions and its priority to positive facts, pp. 357–358).
