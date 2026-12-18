# Supermodularity, single crossing and lattices

Let $(X, \le)$ and $(T, \le)$ be partially ordered sets.

- $X$ is a **lattice** if every pair $x, y \in X$ has a least upper bound $x \vee y$ (the join) and a greatest lower bound $x \wedge y$ (the meet). A subset $S$ of a lattice is a **sublattice** if $x \vee y \in S$ and $x \wedge y \in S$ whenever $x, y \in S$. A product of lattices is a lattice under the componentwise order.
- (**Strong set order.**) For subsets $S, S'$ of a lattice $X$, write $S \sqsubseteq S'$ if $x \wedge x' \in S$ and $x \vee x' \in S'$ for all $x \in S$ and all $x' \in S'$. A set-valued map $t \mapsto S_t$ from $T$ to subsets of $X$ is **ascending** (nondecreasing in the strong set order) if $t \le t'$ implies $S_t \sqsubseteq S_{t'}$. A set $S$ satisfies $S \sqsubseteq S$ exactly when it is a sublattice, and the empty set is related to every set in both directions.
- A function $f$ on a lattice (or on a sublattice $S$) is **supermodular** if

    $$f(x \vee y) + f(x \wedge y) \ge f(x) + f(y)$$

    for all $x, y$ in its domain, and **submodular** if $-f$ is supermodular.

- A function $f : X \times T \to \mathbb{R}$ has **increasing differences** in $(x, t)$ if, for all $x \le x'$ in $X$ and all $t \le t'$ in $T$,

    $$f(x', t') - f(x, t') \ge f(x', t) - f(x, t).$$

- A function $f : X \to \mathbb{R}$ on a lattice is **quasisupermodular** if, for all $x, y \in X$, $f(x) \ge f(x \wedge y)$ implies $f(x \vee y) \ge f(y)$, and $f(x) > f(x \wedge y)$ implies $f(x \vee y) > f(y)$.
- A function $f : X \times T \to \mathbb{R}$ satisfies the **single crossing property** in $(x; t)$ if, for all $x \le x'$ in $X$ and all $t \le t'$ in $T$, $f(x', t) \ge f(x, t)$ implies $f(x', t') \ge f(x, t')$, and $f(x', t) > f(x, t)$ implies $f(x', t') > f(x, t')$.

## Remarks

These order-theoretic notions underlie monotone comparative statics: they compare sets of maximizers and express complementarity between choice variables and parameters without any differentiability. Supermodularity and increasing differences imply their ordinal counterparts, quasisupermodularity and the single crossing property; see [Supermodular functions are quasisupermodular](supermodular-implies-quasisupermodular.md) and [Increasing differences imply the single crossing property](increasing-differences-implies-single-crossing.md).

## Sources

- Paul Milgrom and Chris Shannon, "Monotone Comparative Statics", *Econometrica* 62(1):157–180, 1994, [doi:10.2307/2951479](https://doi.org/10.2307/2951479), Section 2 (lattices and the strong set order, p. 159; the single crossing property, p. 160; quasisupermodularity, p. 162) and Section 3 (supermodularity and increasing differences, p. 164).
