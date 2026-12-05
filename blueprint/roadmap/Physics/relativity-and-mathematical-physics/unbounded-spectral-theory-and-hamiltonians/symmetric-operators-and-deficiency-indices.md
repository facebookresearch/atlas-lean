# Symmetric operators and deficiency indices

A densely defined operator $T$ on a complex Hilbert space is symmetric when $T \subseteq T^*$; its deficiency indices $n_\pm(T) = \dim \ker(T^* \mp i I)$ measure the obstruction to self-adjointness.

Let $\mathcal{H}$ be a complex Hilbert space with inner product $\langle \cdot, \cdot \rangle$ conjugate-linear in the first variable and linear in the second. Let $T : D(T) \to \mathcal{H}$ be a densely defined linear operator with adjoint $T^* : D(T^*) \to \mathcal{H}$.

1. $T$ is **symmetric** if $T \subseteq T^*$, meaning $D(T) \subseteq D(T^*)$ and $\langle \phi, T\psi \rangle = \langle T\phi, \psi \rangle$ for all $\phi, \psi \in D(T)$. Every symmetric operator is closable, and its closure $\overline{T} = T^{**}$ is again symmetric with $T \subseteq \overline{T} \subseteq T^*$.
2. $T$ is **self-adjoint** if $T = T^*$, and **essentially self-adjoint** if $\overline{T} = T^*$.
3. The **deficiency subspaces** of a symmetric operator $T$ are the closed linear subspaces

$$
\mathcal{K}_+(T) = \ker(T^* - i I) = \operatorname{ran}(T + i I)^\perp, \qquad \mathcal{K}_-(T) = \ker(T^* + i I) = \operatorname{ran}(T - i I)^\perp.
$$

4. The **deficiency indices** of $T$ are the Hilbert-space dimensions (cardinals)

$$
n_+(T) = \dim \mathcal{K}_+(T), \qquad n_-(T) = \dim \mathcal{K}_-(T).
$$

For every $z \in \mathbb{C} \setminus \mathbb{R}$, $\|(T - z I)\phi\| \ge |\operatorname{Im} z|\,\|\phi\|$ on $D(T)$, so $\dim \ker(T^* - z I)$ is locally constant on each open half-plane: it equals $n_+(T)$ for all $\operatorname{Im} z > 0$ and $n_-(T)$ for all $\operatorname{Im} z < 0$. Moreover, $n_\pm(\overline{T}) = n_\pm(T)$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Closedness of a partial linear map](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness*, Academic Press, 1975 (ISBN 978-0-12-585002-5)., Chapter X, §X.1, pp. 136–138 (deficiency subspaces and constancy on upper and lower half-planes).
- K. Schmüdgen, *Unbounded Self-Adjoint Operators on Hilbert Space*, Graduate Texts in Mathematics 265, Springer, 2012. https://doi.org/10.1007/978-94-007-4753-1, Chapter 3, §3.1, Definition 3.1 and Proposition 3.7 (symmetric operators and deficiency indices).
