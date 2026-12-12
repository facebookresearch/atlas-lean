# Wavefront relation and mapping properties of Fourier integral operators

Every Fourier integral operator $A \in I^m(X, Y; C)$ associated to a homogeneous canonical relation $C \subseteq (T^*X \setminus 0) \times (T^*Y \setminus 0)$ maps $C_c^\infty(Y)$ into $C^\infty(X)$, extends continuously to $\mathcal{E}'(Y) \to \mathcal{D}'(X)$, and transports wavefront sets along the relation $C$.

**Theorem.** Let $C \subseteq (T^*X \setminus 0) \times (T^*Y \setminus 0)$ be a homogeneous canonical relation and let $A \in I^m(X, Y; C)$ with Schwartz kernel $K_A \in I^m(X \times Y, C')$.

1. **Twisted wavefront relation.** $\mathrm{WF}'(K_A) \subseteq C$, and both boundary slices vanish: $\mathrm{WF}_X(K_A) = \emptyset$ and $\mathrm{WF}'_Y(K_A) = \emptyset$ (because $C$ lies inside $(T^*X \setminus 0) \times (T^*Y \setminus 0)$).
2. **Mapping and wavefront transport.** $A$ maps $C_c^\infty(Y) \to C^\infty(X)$ continuously and extends uniquely by sequential continuity to $A \colon \mathcal{E}'(Y) \to \mathcal{D}'(X)$ (and to $\mathcal{D}'(Y) \to \mathcal{D}'(X)$ when $A$ is properly supported). For every $u \in \mathcal{E}'(Y)$,

$$
\mathrm{WF}(Au) \subseteq C \circ \mathrm{WF}(u) = \{(x, \xi) \in T^*X \setminus 0 : \exists (y, \eta) \in \mathrm{WF}(u),\ (x, \xi; y, \eta) \in C\}.
$$

## Depends on

- [Homogeneous canonical relations and Fourier integral operators](canonical-relations-and-fourier-integral-operators.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)

## Proof depends on

- [Homogeneous canonical relations and Fourier integral operators](canonical-relations-and-fourier-integral-operators.md)
- [Lagrangian distributions $I^m(X, \Lambda)$](lagrangian-distributions.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)
- [Wavefront set of an oscillatory integral](../../distributions/wavefront-sets/wavefront-set-of-oscillatory-integrals.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Section 25.2 (Theorem 25.2.1), [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
- Lars Hörmander, "Fourier integral operators. I", *Acta Mathematica* **127** (1971), 79–183, Section 4.1, [DOI: 10.1007/bf02392052](https://doi.org/10.1007/bf02392052).
