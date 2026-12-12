# $L^2$- and Sobolev boundedness of canonical-graph Fourier integral operators

Every properly supported (or compactly supported) Fourier integral operator $A \in I^0(X, Y; C)$ of order $0$ whose canonical relation $C$ is locally the graph of a homogeneous symplectomorphism extends to a bounded operator $L^2_{\mathrm{comp}}(Y) \to L^2_{\mathrm{loc}}(X)$, and order-$m$ operators map $H^s_{\mathrm{comp}}(Y) \to H^{s - m}_{\mathrm{loc}}(X)$.

**Theorem (Hörmander).** Let $\dim X = \dim Y = n \ge 1$, and let $C \subseteq (T^*X \setminus 0) \times (T^*Y \setminus 0)$ be a homogeneous canonical relation that is a local canonical graph, meaning both projections $C \to T^*X \setminus 0$ and $C \to T^*Y \setminus 0$ are local diffeomorphisms.

1. If $A \in I^0(X, Y; C)$ has compactly supported Schwartz kernel (or is properly supported on compact manifolds $X, Y$), then after a finite microlocal partition of unity into pieces where both projections are injective, each piece satisfies $A_j^* A_j \in \Psi^0_{1,0}(Y)$ by transverse composition ($C_j^{-1} \circ C_j \subseteq \Delta(T^*Y \setminus 0)$), and hence $A$ extends to a bounded linear operator $L^2(Y) \to L^2(X)$.
2. More generally, for every $m, s \in \mathbb{R}$, any $A \in I^m(X, Y; C)$ extends continuously as

$$
A \colon H^s_{\mathrm{comp}}(Y) \longrightarrow H^{s - m}_{\mathrm{loc}}(X)
$$

(and globally $H^s(Y) \to H^{s - m}(X)$ when $X, Y$ are compact without boundary).

## Depends on

- [Homogeneous canonical relations and Fourier integral operators](canonical-relations-and-fourier-integral-operators.md)
- [Transverse composition calculus for Fourier integral operators](transverse-composition-of-fourier-integral-operators.md)

## Proof depends on

- [Transverse composition calculus for Fourier integral operators](transverse-composition-of-fourier-integral-operators.md)
- [Calderón–Vaillancourt $L^2$-boundedness theorem](../pseudodifferential-calculus/calderon-vaillancourt-l2-boundedness.md)
- [Sobolev mapping property of pseudodifferential operators](../pseudodifferential-calculus/sobolev-boundedness-of-pseudodifferential-operators.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Theorem 25.3.1 and Corollary 25.3.2, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
- Lars Hörmander, "Fourier integral operators. I", *Acta Mathematica* **127** (1971), 79–183, Theorem 4.3.1, [DOI: 10.1007/bf02392052](https://doi.org/10.1007/bf02392052).
