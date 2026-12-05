# Von Neumann's self-adjoint extension theorem

A closed symmetric operator $T$ admits self-adjoint extensions if and only if $n_+(T) = n_-(T)$, in which case its self-adjoint extensions are parametrized bijectively by unitary maps $U : \mathcal{K}_+(T) \to \mathcal{K}_-(T)$.

Let $T : D(T) \to \mathcal{H}$ be a densely defined closed symmetric operator on a complex Hilbert space $\mathcal{H}$ (inner product conjugate-linear in the first slot), with deficiency subspaces $\mathcal{K}_\pm = \ker(T^* \mp i I)$ and deficiency indices $n_\pm(T) = \dim \mathcal{K}_\pm$.

**Theorem (von Neumann 1929).**

1. **First von Neumann formula:** The adjoint domain decomposes as the direct sum

$$
D(T^*) = D(T) \dot{+} \mathcal{K}_+ \dot{+} \mathcal{K}_-,
$$

which is orthogonal in the graph inner product $\langle u, v \rangle_T$ given by $\langle u, v \rangle + \langle T^* u, T^* v \rangle$, and for $\phi \in D(T)$, $\psi_+ \in \mathcal{K}_+$, $\psi_- \in \mathcal{K}_-$,

$$
T^*(\phi + \psi_+ + \psi_-) = T\phi + i\psi_+ - i\psi_-.
$$

2. **Existence and classification of self-adjoint extensions:** $T$ admits a self-adjoint extension ($T \subseteq A = A^* \subseteq T^*$) if and only if $n_+(T) = n_-(T)$. When $n_+(T) = n_-(T)$, the self-adjoint extensions of $T$ are in one-to-one correspondence with the unitary operators $U : \mathcal{K}_+ \to \mathcal{K}_-$ via

$$
D(T_U) = \{ \phi + \psi_+ + U\psi_+ : \phi \in D(T),\; \psi_+ \in \mathcal{K}_+ \},
$$

with action $T_U(\phi + \psi_+ + U\psi_+) = T\phi + i\psi_+ - i U\psi_+$.

The proof uses the unbounded Cayley transform $V = (T - i I)(T + i I)^{-1}$, a closed isometry from $\operatorname{ran}(T + i I)$ onto $\operatorname{ran}(T - i I)$ whose unitary extensions on $\mathcal{H}$ correspond exactly to unitary maps $U : \mathcal{K}_+ \to \mathcal{K}_-$. When $n_+(T) \ne n_-(T)$, no unitary extension exists and $T$ has no self-adjoint extension in $\mathcal{H}$.

## Depends on

- [Symmetric operators and deficiency indices](symmetric-operators-and-deficiency-indices.md)
- [Basic criterion for self-adjointness and essential self-adjointness](basic-criterion-for-self-adjointness.md)

## Proof depends on

- [Basic criterion for self-adjointness and essential self-adjointness](basic-criterion-for-self-adjointness.md)
- [Cayley transform of an operator](../../../Analysis/operator-theory/spectral-theory/cayley-transform/cayley-transform.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness*, Academic Press, 1975 (ISBN 978-0-12-585002-5)., Chapter X, §X.1, Theorem X.2 (von Neumann's theory of self-adjoint extensions).
- K. Schmüdgen, *Unbounded Self-Adjoint Operators on Hilbert Space*, Graduate Texts in Mathematics 265, Springer, 2012. https://doi.org/10.1007/978-94-007-4753-1, Chapter 13, §13.1, Theorem 13.10 (classification of self-adjoint extensions via Cayley transforms).
