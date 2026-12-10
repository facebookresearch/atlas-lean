# Covector, vector, and tope axioms for oriented matroids

An oriented matroid can be axiomatized by its covectors (signed sets closed under negation, composition, and elimination), dually by its signed vectors, and in the simple case through its maximal covectors, called topes.

Let $E$ be a finite set. A family $\mathcal{L} \subseteq \{+, -, 0\}^E$ of [signed sets](signed-sets-composition-and-orthogonality.md) is a **covector system** of an oriented matroid on $E$ if it satisfies:

- **(L0)** $0 \in \mathcal{L}$.
- **(L1) Symmetry:** $X \in \mathcal{L} \implies -X \in \mathcal{L}$.
- **(L2) Composition:** $X, Y \in \mathcal{L} \implies X \circ Y \in \mathcal{L}$.
- **(L3) Covector elimination:** for all $X, Y \in \mathcal{L}$ and every $e \in S(X, Y)$, there exists $Z \in \mathcal{L}$ such that $Z(e) = 0$ and $Z(f) = (X \circ Y)(f)$ for all $f \in E \setminus S(X, Y)$.

Note that on $E \setminus S(X, Y)$ the values of $X \circ Y$ and $Y \circ X$ coincide, so (L3) is symmetric in $X$ and $Y$. By duality, a **signed-vector system** $\mathcal{V} \subseteq \{+, -, 0\}^E$ is defined by the exact same four axioms, denoted **(V0)** $0 \in \mathcal{V}$, **(V1)** $-\mathcal{V} = \mathcal{V}$, **(V2)** $X, Y \in \mathcal{V} \implies X \circ Y \in \mathcal{V}$, and **(V3)** vector elimination: for all $X, Y \in \mathcal{V}$ and $e \in S(X, Y)$, there exists $Z \in \mathcal{V}$ with $Z(e) = 0$ and $Z(f) = (X \circ Y)(f)$ for all $f \in E \setminus S(X, Y)$.

Under the conformal partial order $\le$, the minimal nonzero elements of $\mathcal{L}$ are the **signed cocircuits** $\mathcal{C}^* = \min_{\le}(\mathcal{L} \setminus \{0\})$, and the maximal elements of $\mathcal{L}$ are the **topes** $\mathcal{T} = \max_{\le}(\mathcal{L})$. An oriented matroid is **loop-free** if $\mathcal{T} \subseteq \{+, -\}^E$, and **simple** if in addition no two distinct elements $e, f \in E$ satisfy $T(e) = T(f)$ for all $T \in \mathcal{T}$ or $T(e) = -T(f)$ for all $T \in \mathcal{T}$.

For a simple oriented matroid on $E$, the **tope graph** $G(\mathcal{T})$ has vertex set $\mathcal{T}$ with an edge between $T, T' \in \mathcal{T}$ whenever $|S(T, T')| = 1$. Given any nonempty symmetric family $\mathcal{T} \subseteq \{+, -\}^E$ without parallel or antiparallel coordinates, its **induced covector candidate** is

$$
\mathcal{L}(\mathcal{T}) = \{X \in \{+, -, 0\}^E : X \circ T \in \mathcal{T} \text{ for all } T \in \mathcal{T}\},
$$

and $\mathcal{T}$ is a **tope system** (in the sense of Lawrence 1982) if $\mathcal{L}(\mathcal{T})$ satisfies covector elimination (L3).

## Depends on

- [Signed sets, composition, and signed orthogonality](signed-sets-composition-and-orthogonality.md)

## Proof depends on

None.

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §§3.7–3.8 and §4.2, Definition 3.7.1, Theorem 3.8.5, and Theorem 4.2.3, <https://doi.org/10.1017/CBO9780511586507>.
- Jon Folkman and Jim Lawrence, "Oriented matroids", *Journal of Combinatorial Theory, Series B* 25(2) (1978), 199–236, §2, <https://doi.org/10.1016/0095-8956(78)90039-4>.
- Jim Lawrence, "Oriented matroids and multiply ordered sets", *Linear Algebra and its Applications* 48 (1982), 1–12, <https://doi.org/10.1016/0024-3795(82)90094-5>.
