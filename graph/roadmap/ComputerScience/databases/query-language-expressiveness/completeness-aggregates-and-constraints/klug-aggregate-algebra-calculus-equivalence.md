# Klug: relational algebra and calculus with aggregate functions are equivalent

Klug extended relational algebra with an aggregate-formation operator and relational calculus with aggregate terms over safe set-valued subformulas, both applying aggregates to sets of tuples so that equal values in distinct rows count separately, and proved the two languages equally expressive.

**Theorem (Klug, 1982).** Values come from a domain containing the numbers to which aggregates apply. Fix a family $\mathcal F$ of aggregate functions; each $f \in \mathcal{F}$ is applied, as in Klug's definition, to a finite relation $r$ (a set of tuples) together with a column $i$, and is computed from the multiset of $i$-th components of the tuples of $r$, so that two distinct tuples with the same value in column $i$ contribute twice (for example $\mathrm{sum}_i(r) = \sum_{t \in r} t[i]$); the value of $f$ on the empty relation is fixed by the definition of $f$. Let $\mathrm{RA}^{\mathcal{F}}$ be relational algebra extended with aggregate formation $\langle X, f_i \rangle (r) = \{ (t, f_i(\sigma_{X = t}\, r)) : t \in \pi_X(r) \}$, which groups $r$ on the attributes $X$ and appends to each group the value of $f$ on column $i$ (so an empty input yields an empty output); and let $\mathrm{RC}^{\mathcal{F}}$ be relational calculus extended with aggregate terms $f_i(\{\bar y \mid \varphi\})$, whose free variables are those of $\varphi$ other than $\bar y$, restricted by Klug's safety conditions so that every set formed is finite and every variable is range-restricted by a database relation or by the value of an aggregate term over a group that is nonempty. Then for every expression of $\mathrm{RA}^{\mathcal{F}}$ there is a formula of $\mathrm{RC}^{\mathcal{F}}$ defining the same query on every database instance, and conversely.

## Expansion

The translation from algebra to calculus is by induction on expressions, $\langle X, f_i \rangle(r)$ becoming the formula stating that the tuple $t$ lies in $\pi_X(r)$ and that the appended value equals $f_i(\{\bar y \mid r(\bar y) \wedge \bar y[X] = t\})$; the membership condition ensures that groups are nonempty, matching the algebra's convention on empty inputs. The converse adapts Codd's reduction: a safe formula is first brought into a normal form in which every aggregate term occurs over a subformula whose free variables are explicitly range-restricted; such subformulas translate to algebra expressions, and each aggregate term becomes an aggregate-formation step grouped on its free variables, joined back with the context. Aggregates are applied to sets of tuples carrying all the attributes of the subformula, which is what makes distinct rows with equal aggregated values count separately in both languages, and the safety conditions ensure that intermediate relations are finite and range over the active domain extended by aggregate values.

Key unstated prerequisites needed before this node is ready for formalization:

- Klug's duplicate-free definition of aggregate functions on relations and of the aggregate-formation operator.
- The safety (range-restriction) conditions for calculus formulas containing aggregate terms.
- Codd's translation between safe relational calculus and relational algebra, which the proof extends.

## Depends on

- [Codd's theorem: safe-range calculus equals relational algebra](../../relational-calculus/codd-s-theorem-safe-range-calculus-equals-relational-algebra.md)
- [Grouping and aggregation semantics](../../bags-and-nulls/grouping-and-aggregation-semantics.md)

## Proof depends on

- [Codd's theorem: safe-range calculus equals relational algebra](../../relational-calculus/codd-s-theorem-safe-range-calculus-equals-relational-algebra.md)
- [Grouping and aggregation semantics](../../bags-and-nulls/grouping-and-aggregation-semantics.md)

## Sources

- A. Klug, "Equivalence of relational algebra and relational calculus query languages having aggregate functions", Journal of the ACM 29(3) (1982), pp. 699–717, [doi:10.1145/322326.322332](https://doi.org/10.1145/322326.322332) (main equivalence theorem, stated in the abstract and proved in the body of the paper).
