# Positive relational algebras: SPC, SPJR, SPCU and SPJRU

Fix disjoint countably infinite sets $\mathbf{att}$ of attributes (equipped with a fixed total order $\le_{\mathrm{att}}$) and $\mathbf{dom}$ of constants, and a database schema $\mathbf{R}$, a nonempty finite set of relation names $R$ each assigned a finite sort $\mathrm{sort}(R) \subseteq \mathbf{att}$ with arity $\mathrm{arity}(R) = |\mathrm{sort}(R)| \ge 0$. A finite instance $I$ over $\mathbf{R}$ assigns to each $R \in \mathbf{R}$ a finite set $I(R)$ of tuples over $\mathrm{sort}(R)$ (in the named perspective, functions $\mathrm{sort}(R) \to \mathbf{dom}$) or ordered $\mathrm{arity}(R)$-tuples over $\mathbf{dom}$ (in the unnamed perspective), identified via $\le_{\mathrm{att}}$.

Two queries $q_1$ and $q_2$ over $\mathbf{R}$ are equivalent, written $q_1 \equiv q_2$, if they have the same output schema (output arity in the unnamed perspective, output sort in the named perspective) and $q_1(I) = q_2(I)$ for every finite instance $I$ over $\mathbf{R}$. A query $q$ is satisfiable if $q(I)$ is nonempty for some finite instance $I$ over $\mathbf{R}$; $q_\emptyset$ denotes the empty query of a given output schema, returning $\emptyset$ on every finite instance. A query language $\mathcal{Q}_1$ is dominated by $\mathcal{Q}_2$, written $\mathcal{Q}_1 \sqsubseteq \mathcal{Q}_2$, if every query in $\mathcal{Q}_1$ is equivalent to some query in $\mathcal{Q}_2$; $\mathcal{Q}_1$ and $\mathcal{Q}_2$ are equivalent, written $\mathcal{Q}_1 \equiv \mathcal{Q}_2$, if $\mathcal{Q}_1 \sqsubseteq \mathcal{Q}_2$ and $\mathcal{Q}_2 \sqsubseteq \mathcal{Q}_1$. When comparing a named language with an unnamed language, output tuples of a sort $U$ are identified with $|U|$-tuples using $\le_{\mathrm{att}}$.

The unnamed SPC algebra over $\mathbf{R}$ is generated from base queries of two forms:

- each input relation name $R \in \mathbf{R}$, with output arity $\mathrm{arity}(R)$ and semantics $R(I) = I(R)$;
- each unary singleton constant $\{\langle a \rangle\}$ for $a \in \mathbf{dom}$, with output arity $1$ and constant value $\{\langle a \rangle\}$.

If $q_1, q_2$ are SPC queries of arities $\alpha_1, \alpha_2$, the inductive constructors are:

- atomic equality selection $\sigma_{j=a}(q_1)$ ($1 \le j \le \alpha_1$, $a \in \mathbf{dom}$) and $\sigma_{j=k}(q_1)$ ($1 \le j, k \le \alpha_1$), of arity $\alpha_1$, keeping the tuples $t \in q_1(I)$ with $t(j) = a$ or $t(j) = t(k)$ respectively;
- projection $\pi_{j_1,\dots,j_n}(q_1)$ ($n \ge 0$, $1 \le j_i \le \alpha_1$, repeated coordinates allowed), of arity $n$, returning $\{\langle t(j_1), \dots, t(j_n) \rangle \mid t \in q_1(I)\}$;
- Cartesian product $q_1 \times q_2$, of arity $\alpha_1 + \alpha_2$, returning all concatenations of a tuple in $q_1(I)$ with a tuple in $q_2(I)$.

The named SPJR algebra over $\mathbf{R}$ is generated from base queries of two forms:

- each input relation name $R \in \mathbf{R}$, with output sort $\mathrm{sort}(R)$ and semantics $R(I) = I(R)$;
- each unary singleton constant $\{\langle A : a \rangle\}$ for $A \in \mathbf{att}$ and $a \in \mathbf{dom}$, with output sort $\{A\}$ and constant value $\{\langle A : a \rangle\}$.

If $q_1, q_2$ are SPJR queries of sorts $V, W$, the inductive constructors are:

- atomic equality selection $\sigma_{A=a}(q_1)$ ($A \in V$, $a \in \mathbf{dom}$) and $\sigma_{A=B}(q_1)$ ($A, B \in V$), of sort $V$;
- projection $\pi_{A_1,\dots,A_n}(q_1)$ ($n \ge 0$, pairwise distinct $A_i \in V$), of sort $\{A_1, \dots, A_n\}$, restricting tuples to $\{A_1, \dots, A_n\}$;
- natural join $q_1 \bowtie q_2$, of sort $V \cup W$, returning all tuples $t$ over $V \cup W$ with $t[V] \in q_1(I)$ and $t[W] \in q_2(I)$;
- attribute renaming $\delta_f(q_1)$ for an injective map $f : V \to \mathbf{att}$, of sort $f[V]$, sending each tuple $u \in q_1(I)$ to the tuple $v$ over $f[V]$ with $v(f(A)) = u(A)$ for all $A \in V$.

The satisfiable SPC algebra (respectively, satisfiable SPJR algebra) consists of the SPC (respectively, SPJR) queries that are not equivalent to $q_\emptyset$. Extending SPC (respectively, SPJR) by binary union $q_1 \cup q_2$ for queries of the same arity (respectively, the same sort), with neither set difference nor negation in selections, defines the SPCU algebra (respectively, SPJRU algebra).

## Depends on

- [Relational algebra queries](../relational-algebra/expr.md)
- [Relational algebra queries with constants](../relational-algebra/const-expr.md)
- [Named and positional relational carriers](named-positional-relational-carrier-bridge.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>), Sections 3.1-3.2 (pp. 30-32), Chapter 4 introduction (p. 37), Section 4.2 (pp. 42, 47-48), Section 4.4 (pp. 52-59), and Section 4.5 (p. 62).
