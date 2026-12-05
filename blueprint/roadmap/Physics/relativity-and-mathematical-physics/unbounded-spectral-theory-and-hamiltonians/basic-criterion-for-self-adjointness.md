# Basic criterion for self-adjointness and essential self-adjointness

A densely defined symmetric operator $T$ is self-adjoint if and only if it is closed and has vanishing deficiency indices $n_+(T) = n_-(T) = 0$, and essentially self-adjoint if and only if $\operatorname{ran}(T \pm i I)$ are dense.

Let $T : D(T) \to \mathcal{H}$ be a densely defined symmetric operator on a complex Hilbert space $\mathcal{H}$ (inner product conjugate-linear in the first slot).

**Theorem (Basic criterion for self-adjointness).** The following three statements are equivalent:

1. $T$ is self-adjoint ($T = T^*$).
2. $T$ is closed and $\ker(T^* - i I) = \ker(T^* + i I) = \{0\}$, i.e., $n_+(T) = n_-(T) = 0$.
3. $\operatorname{ran}(T + i I) = \mathcal{H}$ and $\operatorname{ran}(T - i I) = \mathcal{H}$.

**Corollary (Criterion for essential self-adjointness).** The following three statements are equivalent:

1. $T$ is essentially self-adjoint ($\overline{T} = T^*$).
2. $\ker(T^* - i I) = \ker(T^* + i I) = \{0\}$, i.e., $n_+(T) = n_-(T) = 0$.
3. $\operatorname{ran}(T + i I)$ and $\operatorname{ran}(T - i I)$ are both dense in $\mathcal{H}$.

In both statements, the points $\pm i$ may be replaced by any pair $z_+, z_- \in \mathbb{C}$ with $\operatorname{Im} z_+ > 0$ and $\operatorname{Im} z_- < 0$. If $T$ is bounded below ($\langle \phi, T\phi \rangle \ge c\|\phi\|^2$), then $n_+(T) = n_-(T)$, and $T$ is essentially self-adjoint if and only if $\ker(T^* - \lambda I) = \{0\}$ for some real $\lambda < c$.

## Depends on

- [Symmetric operators and deficiency indices](symmetric-operators-and-deficiency-indices.md)

## Proof depends on

- [Symmetric operators and deficiency indices](symmetric-operators-and-deficiency-indices.md)
- [The adjoint of a partial linear map](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, rev. ed., Academic Press, 1980 (ISBN 978-0-12-585050-6)., Chapter VIII, §VIII.2, Theorem VIII.3 and Corollary (basic criterion for self-adjointness and essential self-adjointness).
- K. Schmüdgen, *Unbounded Self-Adjoint Operators on Hilbert Space*, Graduate Texts in Mathematics 265, Springer, 2012. https://doi.org/10.1007/978-94-007-4753-1, Chapter 3, §3.1, Proposition 3.11 (characterization of self-adjoint and essentially self-adjoint symmetric operators).
