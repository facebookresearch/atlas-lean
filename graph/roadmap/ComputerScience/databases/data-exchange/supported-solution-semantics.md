# Supported solutions and certain answers in data exchange

A data exchange setting $\mathcal S=(\mathbf S,\mathbf T,\Sigma_{st},\Sigma_t)$ has disjoint source and target
schemas $\mathbf S$ and $\mathbf T$. Each relation has a fixed arity. An instance is a finite set of facts,
with arguments drawn from disjoint countably infinite sets of constants and labelled nulls. A source
database $I$ has no nulls.

The finite set $\Sigma_{st}$ consists of tuple-generating dependencies (TGDs) with source bodies and target
heads. The finite set $\Sigma_t$ consists of TGDs and equality-generating dependencies (EGDs) on the target.
Rule bodies and TGD heads are conjunctions of atoms without nulls. An EGD equates two body variables.
Variables not bound by an existential quantifier are universally quantified.

In a TGD $\rho$ of the form

$$
\varphi(\bar x,\bar y)\ \longrightarrow\ \exists\bar z\,\psi(\bar y,\bar z),
$$

the *frontier* $\bar y$ consists of the variables common to body and head. An *existential choice* $\gamma$
assigns to each pair of $\rho$ and a tuple of constants for $\bar y$ a constant for each variable in $\bar z$.
The choice cannot depend on $\bar x$. Write $\Sigma^\gamma$ for the result of keeping the EGDs in $\Sigma$
and replacing each TGD by all its ground implications obtained by assigning constants to the variables,
with the existential assignments prescribed by $\gamma$ for that frontier tuple.

A target instance $J$ is a *supported solution* for $I$ if some $\gamma$ satisfies both conditions:

- $I\cup J\models\Sigma_{st}^\gamma$ and $J\models\Sigma_t^\gamma$.
- No proper subset of $J$ satisfies these two requirements in place of $J$ **for the same choice** $\gamma$.

Let $Q$ be a first-order target query of arity $k$. Its answer tuples and the values of its quantified variables
range over the terms occurring in the target instance, without adjoining constants from the formula.
The *supported certain answers* $\operatorname{scert}_{\mathcal S}(I,Q)$ are the tuples belonging to $Q(J)$
for every supported solution $J$. With $\mathcal S$ and $Q$ fixed, $\mathrm{SCert}(\mathcal S,Q)$ asks whether
a given $k$-tuple of constants belongs to this set for a given source database $I$. For a Boolean query the
candidate is the empty tuple $()$.

## Remarks

The source's claims beyond the statement above.

Calautti et al. (§3, Theorem 3, p. 8) show that for a positive query (a union of conjunctive queries) the
supported certain answers coincide with the classical certain answers, taken over all target instances $J$
with $I\cup J\models\Sigma_{st}$ and $J\models\Sigma_t$.

## Depends on

- [Tuple- and equality-generating dependencies and the chase](../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)
- [Active domain of a database instance](../dependencies-and-the-chase/active-domain.md)

## Proof depends on

None.

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, *Querying Data Exchange Settings Beyond Positive Queries*, Theory and Practice of Logic Programming 24(2) (2024), 250–278. Locators in the [authors' version, arXiv:2307.03071v1](https://arxiv.org/abs/2307.03071v1): §2, pp. 4–5 including footnote 1; §3, Definitions 1–4, pp. 6–7 and Theorem 3, p. 8; §4, SCERT, p. 9.
