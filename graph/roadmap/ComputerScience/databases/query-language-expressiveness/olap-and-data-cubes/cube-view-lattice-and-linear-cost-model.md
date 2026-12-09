# The order of cube views and the linear cost model

Each group-by of a data cube is a view, and a view can be computed from one that groups more finely, provided the finer view stores summaries that can be rolled up. Harinarayan, Rajaraman and Ullman order the views by this dependence, as a product of the hierarchies of the dimensions, which is a lattice when every hierarchy is one, and measure the cost of answering a query by the size of the view it is answered from.

**Dependence.** For views (queries) $Q_1, Q_2$, write $Q_1 \preceq Q_2$ when $Q_1$ can be answered using only the results of $Q_2$. Two assumptions turn this into an order on the groupings. First, a view stores for each group a summary from which the summary of a union of groups can be computed: the value itself for SUM, COUNT, MIN and MAX, the sum and the count for AVG. The averages alone would not do: grouping the measures as $[0], [2]$ and as $[0, 0], [2]$ gives the same two averages $0$ and $2$, but the average over all rows is $1$ in the first case and $2/3$ in the second. Second, $\preceq$ records only the dependences that come from the grouping attributes and their hierarchies, and so hold for every table, not those that happen to hold in particular data. Without hierarchies, a view is then given by its set of grouping attributes, and $(A) \preceq (B)$ iff $A \subseteq B$; the views of $n$ dimensions then form the *hypercube lattice*, the power set of the dimensions, with $2^n$ elements.

**Dimension hierarchies.** A dimension is described by a finite partial order $(H_i, \preceq_i)$ of its grouping levels, with a bottom element *none* (no grouping on that dimension) and the finest level on top. For instance the time levels day, week, month, year satisfy year $\preceq$ month $\preceq$ day and week $\preceq$ day, while week is incomparable with month and with year.

**Definition (product of the dimension orders).** For $n$ dimensions, the views are the $n$-tuples $(a_1, \ldots, a_n) \in H_1 \times \cdots \times H_n$, ordered componentwise:

$$
(a_1, \ldots, a_n) \preceq (b_1, \ldots, b_n) \iff a_i \preceq_i b_i \text{ for all } i .
$$

This direct product has $\prod_i |H_i|$ views and a top element, the tuple of finest levels, on which every view depends. If every $H_i$ is a lattice, then so is the product, with meets and joins taken in each coordinate; the source calls it the *composite lattice*. In general the product is only a partial order: two levels of one dimension can have two incomparable minimal upper bounds, and then they have no join. The cost model and the algorithms below need only that $\preceq$ is a partial order with a top element.

**Definition (linear cost model).** Each view $w$ has a size $C(w)$, its number of rows. If a set $S$ of views containing the top view is materialized, a query on view $w$ is answered from the cheapest materialized ancestor, at cost

$$
c_S(w) = \min\{\, C(u) : u \in S,\ w \preceq u \,\},
$$

and the objective is the average of $c_S(w)$ over all views $w$. The minimum is defined for every query: $w \preceq \top$ and $\top \in S$. The minimizer need not be unique; only its cost is used.

**Adding one view.** Write $c=c_S$ and materialize $v \notin S$. The new table is

$$
c_{S\cup\{v\}}(w) = \begin{cases}
\min(c(w), C(v)) & w\preceq v,\\
c(w) & w\not\preceq v.
\end{cases}
$$

For a covered query, $v$ is the only new candidate in the minimum; for an uncovered query, there is no new candidate. In particular a covered query whose old cost is already cheaper does not change. This update needs comparisons and a top view, not meet or join operations.

**Example.** For customers grouped by customer $\succ$ nation $\succ$ none and parts by part $\succ$ size, part $\succ$ type, size and type $\succ$ none (size and type incomparable), the composite lattice has $3 \cdot 4 = 12$ views and is not a hypercube.

## Depends on

- [The data cube operator](data-cube-operator.md)
- [Distributive aggregate functions](distributive-and-algebraic-aggregate-functions.md)

## Proof depends on

None.

## Sources

- Venky Harinarayan, Anand Rajaraman and Jeffrey D. Ullman, "Implementing Data Cubes Efficiently", in *Proceedings of the 1996 ACM SIGMOD International Conference on Management of Data*, pp. 205–216, [source text](https://doi.org/10.1145/233269.233333): Section 2, "The Lattice Framework": Section 2.1 (the dependence relation $\preceq$ and the remark that only a partial order with a top element is needed), p. 208; Section 2.2 (lattice notation); Section 2.3 (hierarchies, with the day/week/month/year example of Fig. 2), p. 209; Section 2.4 (composite lattices as direct products of dimension lattices with the componentwise order, and the TPC-D customer and part hierarchies of Figs. 3–4), pp. 209–210; Section 3.1, "The Linear Cost Model" (cost of answering a query is the number of rows of the materialized ancestor used), pp. 210–211.
