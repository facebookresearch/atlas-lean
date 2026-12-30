# Conjunctive query answers as a projection of a join

Let $Q$ be a [conjunctive query](../conjunctive-queries/query.md) with head tuple $\bar u$ and body atoms $R_1(\bar u_1), \dots, R_m(\bar u_m)$, $m \ge 1$, whose entries, in the head and in the body, are
variables or constants, and suppose that $Q$ is [safe](../conjunctive-queries/safe.md): every variable of $\bar u$ occurs in some $\bar u_i$. Let $D$ be a finite relational instance. A map of variables to
values is applied to a tuple entry by entry and leaves constants fixed. The [answer set](../conjunctive-queries/answers-2.md) $Q(D)$ is the set of the tuples $\nu(\bar u)$ over all assignments $\nu$ of values
to the variables with $\nu(\bar u_i) \in R_i^D$ for every $i$.

For each $i$ let $V_i$ be the set of variables of $\bar u_i$, and let $J_i$ be the finite set of maps $\mu$ from $V_i$ to the values of $D$ for which $\mu(\bar u_i) \in R_i^D$. So $J_i$ accounts for the
constants and the repeated variables of the atom; if $V_i = \emptyset$, then $J_i$ holds the empty map when $\bar u_i \in R_i^D$ and is empty otherwise.

Let $J = J_1 \bowtie \dots \bowtie J_m$ be the [natural join](full-join.md), the set of maps on $V_1 \cup \dots \cup V_m$ whose restriction to $V_i$ lies in $J_i$ for every $i$, and let $X$ be
the set of variables of $\bar u$. Then

$$
Q(D) = \{\mu(\bar u) : \mu \in \pi_X(J)\},
$$

where $\pi_X(J)$ is the set of restrictions to $X$ of the maps in $J$.

## Depends on

- [Query](../conjunctive-queries/query.md)
- [Answers](../conjunctive-queries/answers-2.md)
- [Range restriction](../conjunctive-queries/safe.md)
- [Full natural join](full-join.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition), Theorem 4.4.8 and step (ii) of its proof, pp. 60–61 (a rule is equivalent to an algebra expression that combines the body relations, selects on the constants and repeated variables, and projects to the head). <http://webdam.inria.fr/Alice/pdfs/all.pdf>
