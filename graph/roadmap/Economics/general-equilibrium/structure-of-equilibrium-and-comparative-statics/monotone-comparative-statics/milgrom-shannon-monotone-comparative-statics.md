# Milgrom–Shannon monotone comparative statics theorem

Let $X$ be a lattice, $T$ a partially ordered set, and $f : X \times T \to \mathbb{R}$. For $S \subseteq X$ and $t \in T$ let $M(t, S)$ be the set of maximizers of $f(\cdot, t)$ over $S$. The following are equivalent (see [Supermodularity, single crossing and lattices](supermodularity-single-crossing-and-lattices.md) for the terms).

1. For all $t \le t'$ in $T$ and all subsets $S, S'$ of $X$ with $S \sqsubseteq S'$,

    $$M(t, S) \sqsubseteq M(t', S').$$

2. For every $t \in T$ the function $f(\cdot, t)$ is quasisupermodular on $X$, and $f$ satisfies the single crossing property in $(x; t)$.

## Remarks

Maximizers move up in the strong set order with both the parameter and the constraint set exactly when the objective is quasisupermodular in the choice and has the single crossing property in the choice and the parameter. Both conditions are ordinal, so they are preserved by strictly increasing transformations of the objective. By [Supermodular functions are quasisupermodular](supermodular-implies-quasisupermodular.md) and [Increasing differences imply the single crossing property](increasing-differences-implies-single-crossing.md), condition 2 holds whenever every $f(\cdot, t)$ is supermodular and $f$ has increasing differences in $(x, t)$, which recovers [Topkis's monotonicity theorem](topkis-monotonicity-theorem.md).

## Depends on

- [Supermodularity, single crossing and lattices](supermodularity-single-crossing-and-lattices.md)

## Proof depends on

- [Supermodular functions are quasisupermodular](supermodular-implies-quasisupermodular.md)
- [Increasing differences imply the single crossing property](increasing-differences-implies-single-crossing.md)

## Proof sketch

(2 implies 1.) Let $t \le t'$, $S \sqsubseteq S'$, $x \in M(t, S)$ and $x' \in M(t', S')$. Then $x \wedge x' \in S$ and $x \vee x' \in S'$. Since $x$ is optimal in $S$, $f(x, t) \ge f(x \wedge x', t)$, so quasisupermodularity gives $f(x \vee x', t) \ge f(x', t)$, and single crossing (with $x' \le x \vee x'$) gives $f(x \vee x', t') \ge f(x', t')$; hence $x \vee x' \in M(t', S')$. If $f(x \wedge x', t) < f(x, t)$, the strict halves of the two conditions would give $f(x \vee x', t') > f(x', t')$, contradicting the optimality of $x'$ in $S'$; hence $x \wedge x' \in M(t, S)$.

(1 implies 2.) For quasisupermodularity fix $t$ and $x, y \in X$, and take $S = \lbrace x, x \wedge y \rbrace$ and $S' = \lbrace y, x \vee y \rbrace$, which satisfy $S \sqsubseteq S'$. If $f(x, t) \ge f(x \wedge y, t)$ but $f(y, t) > f(x \vee y, t)$, then $x \in M(t, S)$ and $M(t, S') = \lbrace y \rbrace$, so condition 1 would put $x \vee y$ in $\lbrace y \rbrace$, which forces $x \vee y = y$ and contradicts $f(y, t) > f(x \vee y, t)$. If $f(x, t) > f(x \wedge y, t)$ but $f(y, t) \ge f(x \vee y, t)$, then $M(t, S) = \lbrace x \rbrace$ and $y \in M(t, S')$, so condition 1 puts $x \wedge y$ in $\lbrace x \rbrace$; then $x \le y$, so $x \wedge y = x$, contradicting $f(x, t) > f(x \wedge y, t)$. For single crossing take $x \le x'$, $t \le t'$ and the chain $S = S' = \lbrace x, x' \rbrace$. If $f(x', t) \ge f(x, t)$ but $f(x', t') < f(x, t')$, then $x' \in M(t, S)$ and $M(t', S) = \lbrace x \rbrace$, so condition 1 puts $x' \vee x = x'$ in $\lbrace x \rbrace$, a contradiction. If $f(x', t) > f(x, t)$ but $f(x', t') \le f(x, t')$, then $M(t, S) = \lbrace x' \rbrace$ and $x \in M(t', S)$, so condition 1 puts $x' \wedge x = x$ in $\lbrace x' \rbrace$, forcing $x = x'$, a contradiction.

The sufficient condition in the remarks follows by combining condition 2 with [Supermodular functions are quasisupermodular](supermodular-implies-quasisupermodular.md) and [Increasing differences imply the single crossing property](increasing-differences-implies-single-crossing.md).

## Sources

- Paul Milgrom and Chris Shannon, "Monotone Comparative Statics", *Econometrica* 62(1):157–180, 1994, [doi:10.2307/2951479](https://doi.org/10.2307/2951479), Theorem 4 (the monotonicity theorem, p. 162) and Theorem 5 (p. 164).
