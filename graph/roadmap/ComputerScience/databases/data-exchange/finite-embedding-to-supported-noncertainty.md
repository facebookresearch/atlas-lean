# Finite semigroup embedding as failure of a supported certain answer

Fix a data exchange setting $\mathcal S$ with a ternary source relation $F$ and ternary target relations
$G$ and $\mathrm{Aux}$. Its only source-to-target and target dependencies, respectively, are

$$
\begin{aligned}
 F(x,y,z)&\longrightarrow G(x,y,z),\\
 G(x,y,z)&\longrightarrow \exists u,v,w\,\bigl(G(u,v,w)\land \mathrm{Aux}(x,y,z)\bigr).
\end{aligned}
$$

The frontier of the second rule is the whole triple $(x,y,z)$. Take the
[Boolean table violation query](semigroup-table-violation-query.md) as $Q$. It uses only the relation $G$,
with quantifiers ranging over the active domain of the target instance.

For each finite set $A$ of constants and partial operation $f:A\times A\rightharpoonup A$, set

$$
I_{A,f}=\{F(a,b,c):a,b,c\in A,\ f(a,b)\text{ is defined and equals }c\}.
$$

Then $f$ extends to a total associative operation on some finite superset of $A$ if and only if

$$
()\notin\operatorname{scert}_{\mathcal S}(I_{A,f},Q).
$$

In particular, the map to $(I_{A,f},())$ reduces finite semigroup embedding to the **complement** of
$\mathrm{SCert}(\mathcal S,Q)$ in polynomial time.

## Depends on

- [Supported solutions and certain answers in data exchange](supported-solution-semantics.md)
- [The finite semigroup embedding problem](embedding-partial-multiplication-tables.md)
- [A Boolean query for violations of the semigroup table laws](semigroup-table-violation-query.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None.

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, *Querying Data Exchange Settings Beyond Positive Queries*, Theory and Practice of Logic Programming 24(2) (2024), 250–278, [authors' version, arXiv:2307.03071v1](https://arxiv.org/abs/2307.03071v1), §4, proof of Theorem 6, pp. 10–11. The target schema here explicitly includes the auxiliary predicate used in the rule head on p. 10 but omitted from the schema list there.
