# Query-subquery evaluation of Datalog

Fix a Datalog program $P$ and a query rule over the same fixed-arity signature, with
adorned goal rule $Q(\bar u)\leftarrow G^\alpha(\bar v)$. Let $I$ be a finite instance over
the extensional schema of $P$. Query-subquery (QSQ) evaluation maintains sets of tuples:

- for each adorned intensional predicate $R^\gamma$, a request relation $D_{R,\gamma}$ on the
  bound positions and an answer relation $F_{R,\gamma}$ on all positions;
- for each adorned program rule $r$, its supplementary relations $S^r_0,\ldots,S^r_n$ on the
  template attributes $X_0,\ldots,X_n$, where $n$ is its body length.

Start all relations empty, then insert the tuple $\bar v|_\alpha$ of goal constants in
$D_{G,\alpha}$. With no constants this inserts the empty tuple, not the empty set.

For a rule $r$ with head $R^\gamma(\bar h)$ and body $A_1,\ldots,A_n$, use the following
updates until saturation. Insert by set union. New tuples are those not yet processed for
the particular rule or occurrence in that update. A match assigns values to variables,
fixing constants and respecting repeated variables. Write $s(\bar t)$ for evaluation of a
tuple of terms $\bar t$ under an assignment $s$.

1. For each new request in $D_{R,\gamma}$, insert in $S^r_0$ its matching assignment to
   $X_0$ if it matches $\bar h|_\gamma$.
2. For $1\le j\le n$, take each new row $s$ of $S^r_{j-1}$. For an extensional atom
   $A_j=T(\bar t)$ use the tuples of $T$ in $I$. For an intensional atom
   $A_j=T^\delta(\bar t)$ use the current tuples of $F_{T,\delta}$ and also insert
   $s(\bar t|_\delta)$ in $D_{T,\delta}$, even if no answer matches. In either case, for
   each match of $\bar t$ with a tuple that agrees with $s$ on shared variables, insert
   the combined assignment restricted to $X_j$ in $S^r_j$.
3. At each such intensional occurrence, also perform the matching and restriction of step 2
   with new answers in $F_{T,\delta}$ against **all** current rows of $S^r_{j-1}$.
4. For each new row $s$ of $S^r_n$, insert $s(\bar h)$ in $F_{R,\gamma}$.

The order of processing is arbitrary subject to completing all pending updates. Return the
values of $\bar u$ under matches of $\bar v$ with the final tuples of $F_{G,\alpha}$.

## Depends on

- [Adorned Datalog queries](adorned-datalog-queries.md)
- [Supplementary relations of a QSQ template](qsq-templates.md)
- [Answers](../conjunctive-queries-and-join-processing/conjunctive-queries/answers-2.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, §§3.1–3.3 (pp. 31–34), §4.2 (p. 42), §12.1 (pp. 276–277, including Definition 12.1.2) and §13.2 (pp. 320–324, steps (A) through (D), Example 13.2.1 and the fixpoint strategy on p. 323).
