# Hörmander's theorem on propagation of singularities

For a properly supported classical pseudodifferential operator $P \in \Psi^m_{\mathrm{cl}}(X)$ with real homogeneous principal symbol $p$, singularities of any distributional solution $u \in \mathcal{D}'(X)$ outside $\mathrm{WF}(Pu)$ propagate without loss along the null bicharacteristics of $p$.

**Theorem (Hörmander).** Let $X$ be a smooth manifold without boundary, let $P \in \Psi^m_{\mathrm{cl}}(X)$ be properly supported with real-valued homogeneous principal symbol $p = \sigma_m(P)$, and let $u \in \mathcal{D}'(X)$. Then:

1. $\mathrm{WF}(u) \setminus \mathrm{WF}(Pu)$ is contained in $\operatorname{Char}(P) = p^{-1}(0) \subseteq T^*X \setminus 0$; and
2. $\mathrm{WF}(u) \setminus \mathrm{WF}(Pu)$ is invariant under the Hamilton flow of $p$ inside $(T^*X \setminus 0) \setminus \mathrm{WF}(Pu)$: whenever $\gamma \colon I \to \operatorname{Char}(P) \setminus \mathrm{WF}(Pu)$ is a connected null bicharacteristic segment of $p$ and $\gamma(t_0) \in \mathrm{WF}(u)$ for some $t_0 \in I$, one has

$$
\gamma(t) \in \mathrm{WF}(u) \qquad \text{for all } t \in I.
$$

Equivalently, $\mathrm{WF}(u) \setminus \mathrm{WF}(Pu)$ is a union of maximally extended null bicharacteristic intervals contained in $\operatorname{Char}(P) \setminus \mathrm{WF}(Pu)$.

## Depends on

- [Real principal type operators and null bicharacteristics](real-principal-type-and-null-bicharacteristics.md)
- [Hörmander's wavefront set](../../distributions/wavefront-sets/hormander-wavefront-set.md)
- [Microlocal elliptic regularity](../elliptic-pseudodifferential-operators/microlocal-elliptic-regularity.md)

## Proof depends on

- [Positive-commutator microlocal Sobolev propagation estimate](positive-commutator-microlocal-energy-estimate.md)
- [Microlocal elliptic regularity](../elliptic-pseudodifferential-operators/microlocal-elliptic-regularity.md)
- [Egorov's theorem](egorov-theorem.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Theorem 26.1.1, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
- Johannes J. Duistermaat and Lars Hörmander, "Fourier integral operators. II", *Acta Mathematica* **128** (1972), 183–269, Theorem 6.1.1', [DOI: 10.1007/bf02392165](https://doi.org/10.1007/bf02392165).
