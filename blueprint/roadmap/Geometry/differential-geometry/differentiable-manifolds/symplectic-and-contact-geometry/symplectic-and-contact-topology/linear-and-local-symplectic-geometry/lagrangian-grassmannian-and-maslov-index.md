# Lagrangian Grassmannian and the Maslov index

The manifold of Lagrangian subspaces of standard symplectic Euclidean space is the homogeneous space $U(n)/O(n)$, whose fundamental group is infinite cyclic and defines the Maslov index of Lagrangian loops and paths.

Let $(\mathbb R^{2n}, \omega_0)$ ($n \ge 1$) be equipped with the standard form $\omega_0 = \sum_{j=1}^n dx_j \wedge dy_j$ and compatible complex structure $J_0$, identifying $\mathbb R^{2n} \cong \mathbb C^n$ with $z_j = x_j + i y_j$.

1. The **Lagrangian Grassmannian** $\Lambda(n)$ is the space of all $n$-dimensional Lagrangian subspaces $L \subset (\mathbb R^{2n}, \omega_0)$. The unitary group $\operatorname{U}(n)$ acts transitively on $\Lambda(n)$ with stabilizer $\operatorname{O}(n)$ at $\mathbb R^n \subset \mathbb C^n$, giving a diffeomorphism $\Lambda(n) \cong \operatorname{U}(n)/\operatorname{O}(n)$ of dimension $n(n+1)/2$.
2. The map $\det_{\mathbb C}^2 : \Lambda(n) \to S^1$, sending $U \cdot \mathbb R^n$ ($U \in \operatorname{U}(n)$) to $(\det_{\mathbb C} U)^2$, is well defined because $\det(O)^2 = 1$ for every $O \in \operatorname{O}(n)$, and induces an isomorphism $\pi_1(\Lambda(n)) \xrightarrow{\sim} \pi_1(S^1) \cong \mathbb Z$.
3. The **Maslov index** of a continuous loop $\gamma : S^1 \to \Lambda(n)$ is the degree $\mu(\gamma) = \deg(\det_{\mathbb C}^2 \circ \gamma) \in \mathbb Z$. More generally, for a smooth path $\Lambda : [a, b] \to \Lambda(n)$ and a fixed reference Lagrangian $V \in \Lambda(n)$, the **Robbin–Salamon Maslov index** $\mu(\Lambda, V) \in \frac{1}{2}\mathbb Z$ is uniquely characterized by homotopy invariance with fixed endpoints, catenation additivity, naturality under $\operatorname{Sp}(2n, \mathbb R)$, and normalization via crossing forms $Q(\Lambda, V; t)(v) = \omega_0(v, \dot v)$ at regular crossings $t$ where $\Lambda(t) \cap V \neq \{0\}$.

## Depends on

- [Is Lagrangian](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-lagrangian.md)
- [Is Lagrangian iff is Totally Isotropic and two mul finrank eq](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-lagrangian-iff-is-totally-isotropic-a-2.md)
- [Contractibility of compatible almost complex structures](contractibility-of-compatible-almost-complex-structures.md)

## Proof depends on

- [Is Lagrangian](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-lagrangian.md)
- [Is Lagrangian iff is Totally Isotropic and two mul finrank eq](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-lagrangian-iff-is-totally-isotropic-a-2.md)
- [Contractibility of compatible almost complex structures](contractibility-of-compatible-almost-complex-structures.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §2.3–2.4 (The Lagrangian Grassmannian and Maslov index).
- J. Robbin and D. Salamon, *The Maslov index for paths*, Topology 32 (1993), 827–844, Theorem 2.3, [doi:10.1016/0040-9383(93)90052-W](https://doi.org/10.1016/0040-9383(93)90052-W).
