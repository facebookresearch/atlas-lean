# Cryptomorphic equivalence of circuits, vectors, covectors, and topes

For a finite oriented matroid, the signed-circuit, signed-vector, covector, and (in the simple case) tope axiom systems are cryptomorphically equivalent: vectors and covectors are orthogonal complements and conformal closures of circuits and cocircuits, and topes recover all covectors.

Let $E$ be a finite set.

1. (**Circuits and vectors**) A family $\mathcal{V} \subseteq \{+, -, 0\}^E$ satisfies the [signed-vector axioms](covector-and-tope-axioms.md) (V0)–(V3) if and only if $\mathcal{V}$ is the set of all finite conformal compositions of signed circuits of a unique finite oriented matroid $M = (E, \mathcal{C})$ (equivalently $\mathcal{V} = (\mathcal{C}^*)^\perp$), and inversely $\mathcal{C} = \min_{\le}(\mathcal{V} \setminus \{0\})$ (equivalently support-minimal nonzero elements of $\mathcal{V}$).
2. (**Circuits and covectors**) A family $\mathcal{L} \subseteq \{+, -, 0\}^E$ satisfies the covector axioms (L0)–(L3) if and only if $\mathcal{L} = \mathcal{C}^\perp$ for a unique finite oriented matroid $M = (E, \mathcal{C})$ (equivalently $\mathcal{L}$ is the signed-vector system of the [exact dual](exact-dual-oriented-matroid.md) $M^*$), and inversely $\mathcal{C}^* = \min_{\le}(\mathcal{L} \setminus \{0\})$ and $\mathcal{V} = \mathcal{L}^\perp$, $\mathcal{L} = \mathcal{V}^\perp$.
3. (**Covectors and topes**) If $M$ is a simple finite oriented matroid, then $\mathcal{L}$ is uniquely determined by its set of maximal covectors $\mathcal{T} = \max_{\le}(\mathcal{L})$ via

$$
\mathcal{L} = \{X \in \{+, -, 0\}^E : X \circ T \in \mathcal{T} \text{ for all } T \in \mathcal{T}\},
$$

giving a bijection between simple finite oriented matroids on $E$ and tope systems satisfying Lawrence's tope axioms.

## Depends on

- [Signed-circuit axioms for finite oriented matroids](signed-circuit-axioms.md)
- [Covector, vector, and tope axioms for oriented matroids](covector-and-tope-axioms.md)
- [Exact dual of a finite oriented matroid](exact-dual-oriented-matroid.md)

## Proof depends on

- [Equivalence of weak and strong signed-circuit elimination](strong-and-weak-signed-circuit-elimination.md)
- [Exact dual of a finite oriented matroid](exact-dual-oriented-matroid.md)
- [Covector, vector, and tope axioms for oriented matroids](covector-and-tope-axioms.md)

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §§3.7–3.8 and §4.2, Theorem 3.7.5, Proposition 3.7.12, and Theorem 3.8.5, <https://doi.org/10.1017/CBO9780511586507>.
- Jon Folkman and Jim Lawrence, "Oriented matroids", *Journal of Combinatorial Theory, Series B* 25(2) (1978), 199–236, §2, <https://doi.org/10.1016/0095-8956(78)90039-4>.
- Jim Lawrence, "Oriented matroids and multiply ordered sets", *Linear Algebra and its Applications* 48 (1982), 1–12, <https://doi.org/10.1016/0024-3795(82)90094-5>.
