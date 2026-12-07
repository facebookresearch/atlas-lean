# Pullback of distributions and wavefront set bound

Let $X \subseteq \mathbb{R}^{n_1}$ and $Y \subseteq \mathbb{R}^{n_2}$ be open sets and $f \colon X \to Y$ a $C^\infty$ map. If the wavefront set of $u \in \mathcal{D}'(Y)$ avoids the set of normals $N_f$ of $f$, then the pullback $f^* u \in \mathcal{D}'(X)$ exists uniquely by sequential continuity and obeys the cotangent pullback bound.

Define the set of normals of $f$ in $T^*Y \setminus 0$ by

$$
N_f = \{(f(x), \eta) \in Y \times (\mathbb{R}^{n_2} \setminus \{0\}) : (df_x)^t \eta = 0\},
$$

where $(df_x)^t \colon (\mathbb{R}^{n_2})^* \to (\mathbb{R}^{n_1})^*$ is the transpose of the differential $df_x$. For any closed conic subset $\Gamma \subseteq T^*Y \setminus 0$ satisfying $\Gamma \cap N_f = \emptyset$, set

$$
f^* \Gamma = \{(x, (df_x)^t \eta) \in T^*X \setminus 0 : (f(x), \eta) \in \Gamma\}.
$$

**Theorem.** The pullback $u \mapsto u \circ f$ on $C^\infty(Y)$ extends uniquely to a sequentially continuous linear map $f^* \colon \mathcal{D}'_\Gamma(Y) \to \mathcal{D}'_{f^*\Gamma}(X)$, and every $u \in \mathcal{D}'(Y)$ with $\mathrm{WF}(u) \cap N_f = \emptyset$ satisfies

$$
\mathrm{WF}(f^* u) \subseteq f^* \mathrm{WF}(u).
$$

When $f \colon X \to Y$ is a diffeomorphism, $N_f = \emptyset$ and $\mathrm{WF}(f^* u) = f^* \mathrm{WF}(u)$, showing that $\mathrm{WF}(u)$ transforms as a well-defined closed conic subset of $T^*M \setminus 0$ on any smooth manifold $M$.

## Depends on

- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Hörmander topology on distributions with prescribed wavefront cone](hormander-topology-on-distributions-with-wavefront-bound.md)

## Proof depends on

- [Hörmander's wavefront set](hormander-wavefront-set.md)
- [Hörmander topology on distributions with prescribed wavefront cone](hormander-topology-on-distributions-with-wavefront-bound.md)
- [Non-stationary phase estimate](../oscillatory-integrals-and-kernels/non-stationary-phase-estimate.md)
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 8.2.4, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
