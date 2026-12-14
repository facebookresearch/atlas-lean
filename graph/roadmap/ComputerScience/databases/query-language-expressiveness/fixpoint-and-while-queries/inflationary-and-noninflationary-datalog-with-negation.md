# Inflationary and noninflationary Datalog with negation

Here a $\mathrm{datalog}^\neg$ program $P$ is a [Datalog program with negation](../../datalog/stratified-negation/stratifications-and-the-precedence-graph.md) whose rule bodies contain no inequalities: each body literal is an atom or a negated atom, under the active-domain semantics. Let $T_P$ be its immediate consequence operator, as defined there; $T_P(K)$ contains the facts of $K$ over the edb relations, those not occurring in heads of rules.

- **Inflationary semantics** ($\mathrm{datalog}^\neg$). Let $\Gamma_P(K) = K \cup T_P(K)$. For an instance $I$ over the edb relations, $\Gamma_P(I) \subseteq \Gamma_P^2(I) \subseteq \Gamma_P^3(I) \subseteq \cdots$, and this sequence reaches a fixpoint $\Gamma_P^\infty(I)$ after finitely many steps, each step being a *stage*. The restriction of $\Gamma_P^\infty(I)$ to the idb relations, or to a designated subset of them, is the *image* (or answer) of $P$ on $I$.
- **Noninflationary semantics** ($\mathrm{datalog}^{\neg\neg}$). Rules may also have a negated atom $\neg A$ as head, which is read as the deletion of $A$. One firing of the rules adds the positive facts inferred and removes each fact $A$ for which $\neg A$ is inferred, unless $A$ is also inferred in the same firing. The firings are repeated from the input instance, and the image is read from the fixpoint when one is reached. Termination is not guaranteed; if no fixpoint is reached, the image of $P$ on $I$ is undefined.

## Depends on

- [Stratifications and the precedence graph of a Datalog program with negation](../../datalog/stratified-negation/stratifications-and-the-precedence-graph.md)

## Proof depends on

None.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Section 14.3, pp. 355–358 (rules with positive and negative literals, programs, the immediate consequence operator and the inflationary semantics, pp. 356–357; the noninflationary semantics with deletions and its priority to positive facts, and a program that never reaches a fixpoint, pp. 357–358).
