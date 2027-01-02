# Equal pair clocks and different three-lineage laws in two Cannings models

For each $N\ge 3$, label the children and the parents by $0,\ldots,N-1$. Use independent copies of a random parent map in successive generations. Consider these two laws:

- Under $U$, each child chooses a parent independently and uniformly.
- Under $S$, with probability $1/N$ all children have the same uniformly chosen parent. Otherwise the map is a uniformly chosen permutation.

For $b\in\{2,3\}$ start with $b$ distinct children. Let $T_b$ be the first positive generation backwards at which fewer than $b$ distinct ancestors remain, with value $\infty$ if this never happens. Write $u_N=1-1/N$ and $v_N=1-2/N$.

Both laws are Cannings models with pair-coalescence probability $c_N=1/N$. For every integer $k\ge 0$,

$$
\Pr_U(T_2>k)=\Pr_S(T_2>k)=u_N^k,\qquad
\Pr_U(T_3>k)=(u_N v_N)^k,\qquad \Pr_S(T_3>k)=u_N^k.
$$

For each fixed $t\ge 0$, as $N\to\infty$,

$$
\Pr_U(T_3>\lfloor Nt\rfloor)\longrightarrow e^{-3t},\qquad
\Pr_S(T_3>\lfloor Nt\rfloor)\longrightarrow e^{-t}.
$$

## Depends on

- [Cannings model of a haploid population](../../../coalescent-theory/multiple-merger-coalescents/cannings-models/cannings-model.md)
- [Pair-coalescence probability of a Cannings model](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/pair-coalescence.md)
- [Ancestor](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/ancestor.md)
- [Genealogy](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/genealogy.md)
- [Uniform distribution on a finite type](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Natural-valued floor and ceiling](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- [The probability that two distinct children share a parent](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/expect-pair.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Two-sided bound for $\log(1 - x)$](../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/log-one-sub-bounds.md)
- [Squeeze theorem for limits in an order topology](../../../../Analysis/sequences-and-series/limits-of-real-sequences/squeeze.md)

## Expansion

Separate the permutation invariance of the two map laws, the no-merger probability for a fixed set of distinct labels, its iteration over generations and the limit of the two survival functions.

## Sources

- The comparison is derived here. The linked Cannings model, ancestor, genealogy and pair-coalescence definitions supply the parent-map and sampling conventions only.
