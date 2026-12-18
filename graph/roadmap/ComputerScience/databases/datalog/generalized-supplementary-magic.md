# Generalized supplementary magic for Datalog

Let $(P,q)$ be a Datalog query with adorned goal rule $Q(\bar u)\leftarrow G^\alpha(\bar v)$.
Use a common fixed-arity signature for $P$ and $q$ and a finite input instance over the
extensional schema of $P$.
Use the primitive form of **generalized supplementary magic**, retaining every supplementary
relation of the QSQ templates. For each adorned intensional predicate $R^\gamma$, use a fresh
predicate $D_{R,\gamma}$ for its bound arguments and a fresh predicate $F_{R,\gamma}$ for its
full tuples. Write $\bar t|_\gamma$ for the arguments of a tuple $\bar t$ at bound positions
in their original order.

Construct $P^m$ as follows. For each adorned program rule $r$ with head $R^\gamma(\bar h)$
and ordered body $A_1,\ldots,A_n$, let $\bar x_j$ list the template attributes $X_j$ in schema
order and use fresh predicates $S^r_j$ for $0\le j\le n$. Add the two endpoint rules

$$
S^r_0(\bar x_0)\leftarrow D_{R,\gamma}(\bar h|_\gamma),\qquad
F_{R,\gamma}(\bar h)\leftarrow S^r_n(\bar x_n).
$$

For $1\le j\le n$, put $A'_j=A_j$ for an extensional atom and
$A'_j=F_{T,\delta}(\bar t)$ for an intensional atom $A_j=T^\delta(\bar t)$. Add

$$
S^r_j(\bar x_j)\leftarrow S^r_{j-1}(\bar x_{j-1}), A'_j.
$$

For each such intensional occurrence also add the request rule

$$
D_{T,\delta}(\bar t|_\delta)\leftarrow S^r_{j-1}(\bar x_{j-1}).
$$

Finally add the seed fact $D_{G,\alpha}(\bar v|_\alpha)$ to $P^m$, using a nullary fact
when the goal has no bound position. The only supplied data for request predicates are
this seed; the extensional data of $P$ are unchanged. The new query rule $q^m$ is

$$
Q(\bar u)\leftarrow F_{G,\alpha}(\bar v).
$$

## Depends on

- [Adorned Datalog queries](adorned-datalog-queries.md)
- [Supplementary relations of a QSQ template](qsq-templates.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, §§3.1–3.3 (pp. 31–34), §4.2 (p. 42), §12.1 (pp. 276–277), §13.2 (pp. 318–322, steps (A) through (D)) and §13.3 (pp. 325–327, in particular the primitive rules on p. 326 and the correspondence with the QSQ steps). Exercise 13.16(a), p. 339, asks for the general specification.
