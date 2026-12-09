# Conjunctive queries are preserved under homomorphisms

For a finite set $C$ of constants, write $(D, \bar a) \to_C (D', \bar b)$ for databases $D, D'$ and tuples
$\bar a, \bar b$ of equal length in their respective active domains when there is a map $h$ from $\mathrm{Dom}(D)$ to $\mathrm{Dom}(D')$ that is the
identity on $C \cap \mathrm{Dom}(D)$, sends every fact $R(c_1, \dots, c_m)$ of $D$ to a fact $R(h(c_1), \dots, h(c_m))$
of $D'$, and satisfies $h(\bar a) = \bar b$.

Databases assign to each relation name in $\mathbb N$ a finite set of finite tuples over $\mathbb N$.
The active domain $\mathrm{Dom}(D)$ consists of values occurring in any database fact; infinitely many relations may be nonempty, so this whole active domain need not be finite.
The active-domain map is represented by a total function $h : \mathbb N \to \mathbb N$, with the stated conditions restricted to the source active domain. No injectivity or surjectivity is required.

Let $q(\bar x)$ be a $k$-ary conjunctive query and let $C$ be the set of constants occurring in $q$.
The query is admissible over a finite relational schema: its body is nonempty, its head consists only of variables occurring in body atoms, and each body atom names a relation of the schema with its arity.
Constants and variables are disjoint terms indexed by $\mathbb N$. The arity $k$ is the head length, counting repeated head variables position by position.
For all databases $D, D'$ and tuples $\bar a \in \mathrm{Dom}(D)^k$, $\bar b \in \mathrm{Dom}(D')^k$, if
$(D, \bar a) \to_C (D', \bar b)$ and $\bar a \in q(D)$, then $\bar b \in q(D')$.
This includes Boolean queries with $k = 0$ and both tuples empty.

## Remarks

The source's claims beyond the statement above.

> An unnamed (database) schema is a partial function $S : \mathrm{Rel} \to \mathbb{N}$ such that $\mathrm{Dom}(S)$ is finite. For a relation name $R \in \mathrm{Dom}(S)$, the arity of $R$ under $S$, denoted $\mathrm{ar}_S(R)$, is defined as $S(R)$.
>
> A database instance $D$ of an unnamed schema $S$ is a function $D : \mathrm{Dom}(S) \to \mathrm{uRI}$ such that $\mathrm{ar}(D(R)) = \mathrm{ar}_S(R)$, for every $R \in \mathrm{Dom}(S)$.

— Arenas, Barceló, Libkin, Martens and Pieris, Definitions 2.3 and 2.4, pp. 11–12; $\mathrm{uRI}$ is their set of unnamed relation instances, each a finite set of database tuples of the same arity.

> To this end, for a finite set of constants $C \subseteq \mathrm{Const}$, we define an injective function $V_C : \mathrm{Const} \to \mathrm{Const} \cup \mathrm{Var}$ such that
>
> - $V_C$ is the identity on $C$ and
> - $V_C(a) \in \mathrm{Var}$ for every $a \notin C$.
>
> We then write $(D, \bar a) \to_C (D', \bar b)$ if $(V_C(D), V_C(\bar a)) \to (D', \bar b)$.

— Arenas, Barceló, Libkin, Martens and Pieris, p. 103, before Example 13.4.

**Derived, not stated in the source.** The databases of the statement above may name infinitely many relations, a wider class than the source's databases of a schema with finitely many relation names. The statement's relation $\to_C$ is the direct form of the source's: a homomorphism from $(V_C(D), V_C(\bar a))$ to $(D', \bar b)$ composed with $V_C$ is a map $h$ as in the statement, and conversely such an $h$ gives that homomorphism, since $V_C$ is injective.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, [open-access PDF](https://raw.githubusercontent.com/pdm-book/community/de4fad0db7400df2d31cb0ea3bfa00fe77ece406/pdm-public.pdf) (<https://github.com/pdm-book/community>): Definitions 2.3 and 2.4 (pp. 11–12), the definition of $\to_C$ before Example 13.4 (p. 103), Definition 13.5 and Proposition 13.6 (p. 104).
