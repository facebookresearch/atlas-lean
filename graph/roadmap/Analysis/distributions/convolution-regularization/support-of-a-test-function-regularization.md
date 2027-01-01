# Support bound for convolution of a distribution with a test function

For a distribution $T$ on $\mathbb R^n$ and $k\in C_c^\infty(\mathbb R^n;\mathbb C)$, the closed supports satisfy

$$
\operatorname{supp}(T*k)\subseteq\{a+b:a\in\operatorname{supp}T,\ b\in\operatorname{supp}k\}.
$$

A point is outside the support of a distribution if the distribution vanishes on a neighbourhood of the point. For a continuous function its support is the closure of the set where it is nonzero.

## Depends on

- [Convolution of a distribution with a compactly supported test function](convolution-of-a-distribution-with-a-test-function.md)
- [The closed set outside which tests vanish](../support-of-a-distribution/the-closed-set-outside-which-tests-vanish.md): the distributional support of $T$.
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Support of an affine test-function pullback](../test-function-pullbacks/tsupport-affine-precomp-clm.md): the support of $y\mapsto k(x-y)$.
- [A distribution vanishes on tests with disjoint support](disjoint-support-pairing.md)
- [The sum of a closed set and a compact set is closed](closed-plus-compact.md)

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=71), 1 December 2026, §6.1.2, Proposition 6.6(1), (6.15), p. 71; the compactly supported test-function case is posed as an exercise in §6.3, Exercise 6.1(c), p. 75. For the supports see §4.1, Definition 4.1 and the preceding recall of Definition 1.5, p. 45. For closedness of the sum, see the [pinned closed-plus-compact result](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Pointwise.lean#L236-L240) in its additive form.
