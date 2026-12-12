# Topkis's Monotonicity Theorem

Topkis's theorem states that minimizers of a submodular function over the sections of a sublattice move up in the strong set order as the parameter increases; equivalently, maximizers of a supermodular function do.

## Statement

Let $X$ and $T$ be lattices, let $S \subseteq X \times T$ be a sublattice, and for $t \in T$ let $S_t = \lbrace x \in X : (x, t) \in S \rbrace$. Let $f : S \to \mathbb{R}$ be submodular on $S$ (see [Supermodularity, Single Crossing, and Lattices](supermodularity-single-crossing-and-lattices.md)). Then the map

$$t \mapsto \operatorname*{arg\,min}_{x \in S_t} f(x, t)$$

is ascending on $T$. Equivalently, if $f$ is supermodular on $S$, then the map sending $t$ to the set of maximizers of $f(\cdot, t)$ over $S_t$ is ascending on $T$.

## Depends on

- [Supermodularity, Single Crossing, and Lattices](supermodularity-single-crossing-and-lattices.md)

## Proof depends on

- [Supermodularity, Single Crossing, and Lattices](supermodularity-single-crossing-and-lattices.md)

## Proof

**Proof sketch.** Let $t \le t'$ in $T$, let $x$ minimize $f(\cdot, t)$ over $S_t$, and let $x'$ minimize $f(\cdot, t')$ over $S_{t'}$. Since $t \wedge t' = t$ and $t \vee t' = t'$, and $S$ is a sublattice,

$$(x \wedge x', t) = (x, t) \wedge (x', t') \in S, \qquad (x \vee x', t') = (x, t) \vee (x', t') \in S,$$

so $x \wedge x' \in S_t$ and $x \vee x' \in S_{t'}$. Submodularity of $f$ on $S$ gives

$$f(x \wedge x', t) + f(x \vee x', t') \le f(x, t) + f(x', t').$$

Minimality gives $f(x, t) \le f(x \wedge x', t)$ and $f(x', t') \le f(x \vee x', t')$. Adding these two inequalities and comparing with the previous display forces both to be equalities, so $x \wedge x'$ minimizes $f(\cdot, t)$ over $S_t$ and $x \vee x'$ minimizes $f(\cdot, t')$ over $S_{t'}$. This is the strong set order relation between the two sets of minimizers; if either set is empty the relation holds trivially. The maximization form follows by applying the result to $-f$, which is submodular exactly when $f$ is supermodular.

## Sources

- Donald M. Topkis, "Minimizing a Submodular Function on a Lattice", *Operations Research* 26(2):305–321, 1978, [doi:10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305).
