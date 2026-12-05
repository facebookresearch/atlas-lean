# Distributive aggregate functions

Whether a cube can be computed from its core GROUP BY, rather than from the base data for each of its $2^N$ group-bys, depends on the aggregate function. Gray and coauthors sort aggregates into three classes by how much information about a sub-aggregate is needed to combine sub-aggregates.

**Definition.** Let $F$ map finite non-empty bags over a set $X$ to a set $Y$. Consider bags $X_1, \ldots, X_J$, all non-empty, and their bag union $X_1 \uplus \cdots \uplus X_J$.

- $F$ is *distributive* if there is a function $G$ on finite non-empty bags over $Y$ such that, for all such families,

    $$
    F(X_1 \uplus \cdots \uplus X_J) = G(\{\!\{F(X_1), \ldots, F(X_J)\}\!\}).
    $$

**Examples.** COUNT, MIN, MAX and SUM are distributive: add the partial counts, and use MIN, MAX or SUM respectively on the other partial results.

**Contrast: AVG needs the sum and the count.** For non-empty bags of rational numbers, summarize each bag by two numbers: its sum and its count. The average of the union is

$$
\mathrm{AVG}(X_1\uplus\cdots\uplus X_J)
=\frac{\sum_{j=1}^{J}\mathrm{SUM}(X_j)}{\sum_{j=1}^{J}\mathrm{COUNT}(X_j)}.
$$

The numerator adds each input exactly once, counting multiplicity, and the denominator counts those same inputs. The summary has two numeric fields; that does not mean arbitrary-precision sums and counts occupy a fixed number of bits.

Gray and coauthors call an aggregate *algebraic* when subgroups can be summarized by a fixed-size record such as this one. Their distinction from *holistic* aggregates concerns how much information must actually be retained, not merely how many fields are named: a field containing the original bag still stores that bag. They give median, most frequent value and rank as examples of the holistic class. This is the paper's informal storage classification, not a lower bound over arbitrary mathematical encodings.

**Proposition (super-aggregates from sub-aggregates).** In the data cube of $R$ under a distributive $F$ with combiner $G$, let $i \in S$ and $u \in \pi_{S \setminus \{i\}}(R)$. Then the value of $\mathrm{cell}_{S \setminus \{i\}}(u)$ is $G$ applied to the bag of values of the cells $\mathrm{cell}_S(u, x)$ for the values $x$ with $(u, x) \in \pi_S(R)$.

**Proof.** The bag of measures grouped under $S \setminus \{i\}$ at $u$ is the bag union, over those $x$, of the non-empty bags grouped under $S$ at $(u, x)$; apply the definition of distributivity. $\square$

Hence a cube of a distributive aggregate can be computed from the core by aggregating away one dimension at a time; for $F = G$ this is the source's rule

$$
\mathrm{CUBE}(\mathrm{ALL}, x_2, \ldots, x_N) = F(\{\!\{\mathrm{CUBE}(i, x_2, \ldots, x_N) : i\}\!\}).
$$

Here $i$ ranges over the observed groups. Each group contributes one occurrence of its subtotal: if two distinct groups each sum to 7, the combined SUM is 14, not 7.

For AVG, the intermediate state of a bag $A$ is $s(A)=(\mathrm{SUM}(A),|A|)\in\mathbb Q\times\mathbb N$. Merge states by $(x,n)\oplus(y,m)=(x+y,n+m)$. Then $s(A\uplus B)=s(A)\oplus s(B)$; associativity and commutativity follow componentwise. The empty partial state $(0,0)$ is an identity for merging, **not** an average. Finalize $(x,n)$ as $x/n$ only when $n>0$, as it is for an observed group. For the groups $[0,0,0]$ and $[4]$, the merged state $(4,4)$ gives $1$; averaging the group averages gives $2$.

## Depends on

- [The data cube operator](data-cube-operator.md)

## Proof depends on

- [The data cube operator](data-cube-operator.md)

## Sources

- Jim Gray, Surajit Chaudhuri, Adam Bosworth, Andrew Layman, Don Reichart, Murali Venkatrao, Frank Pellow and Hamid Pirahesh, "Data Cube: A Relational Aggregation Operator Generalizing Group-By, Cross-Tab, and Sub-Totals", *Data Mining and Knowledge Discovery* 1(1):29–53, 1997, [source text](https://doi.org/10.1023/A:1009726021843); read in the Microsoft Research technical report version MSR-TR-97-32, [source text](https://arxiv.org/abs/cs/0701155): Section 5, "Computing Cubes and Roll-ups": the distributive / algebraic / holistic trichotomy with its equations for combining subgroup results and subgroup summaries, the examples COUNT, MIN, MAX, SUM, Average, standard deviation, MaxN, MinN, center_of_mass, Median, MostFrequent and Rank, and the computation of super-aggregates of distributive and algebraic functions from the core, printed technical report pp. 10–11 (PDF pp. 13–14).
