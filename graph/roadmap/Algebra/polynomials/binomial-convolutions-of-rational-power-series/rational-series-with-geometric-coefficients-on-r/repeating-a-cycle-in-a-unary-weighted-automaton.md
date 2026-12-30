# Repeating a cycle in a unary weighted automaton

Let a weighted automaton over a field $K$ on the alphabet $\{a\}$ have $N$ states.
Suppose that for every length $n\ge0$ at most one path labelled $a^n$ has nonzero
weight, including its initial and final weights. Let $s_n$ be the sum of the weights
at length $n$ and put $d=N!$.

For each $0\le r<d$ either $s_n=0$ for every $n\ge N$ congruent to $r$ modulo $d$,
or the class has a first index $n_r\ge N$ with $s_{n_r}\ne0$ among its indices at
least $N$, and there exists $b_r\in K^\times$ with

$$
s_{n_r+td}=s_{n_r} b_r^t\qquad(t\ge0).
$$

In the second case one may take $b_r=w^{d/h}$, where $w$ is the product of transition
weights on a closed subpath of length $1\le h\le N$ in the nonzero path at $n_r$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Weighted automata over a semiring](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/weighted-automata-over-a-semiring.md)

## Proof depends on

- [Weighted automata over a semiring](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/weighted-automata-over-a-semiring.md): repeating a closed subpath changes only the product of the transition weights.
- Among $N+1$ visits to $N$ states some state occurs twice.

## Expansion

Check the empty state set and the empty word. At each longer length use uniqueness
of a nonzero path, not just existence of a path with the desired weight.

## Sources

The factorial step is derived by repeating a closed subpath. For comparison see J. Bell and D. Smertnig, *Noncommutative rational Pólya series*,
arXiv:1906.07271v3, §9, p. 32.
