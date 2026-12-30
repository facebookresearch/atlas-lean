# Linearization of the double-well equation at the optimal profile

Let $F(s) = \frac14 (s^2 - 1)^2$, let $q(z) = \tanh(z / \sqrt 2)$ be the [interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), and for a function $w$ on $\mathbb R$ let

$$
L w = - w'' + F''(q)\, w, \qquad F''(q) = 3 q^2 - 1 .
$$

1. **Kernel.** $L q' = 0$, and every bounded $w \in C^2(\mathbb R)$ with $L w = 0$ is a multiple of $q'$.
2. **Spectral gap.** For every real $w \in H^1(\mathbb R)$

    $$
    \int_{\mathbb R} \bigl( (w')^2 + F''(q)\, w^2 \bigr) dz \ge 0 ,
    $$

    and if $\int_{\mathbb R} w q' \, dz = 0$, then the left side is at least $\frac32 \int_{\mathbb R} w^2\, dz$. The constant $\frac32$ is attained by $w(z) = q(z) \operatorname{sech}(z / \sqrt 2)$.
3. **Solvability.** Let $g \colon \mathbb R \to \mathbb R$ be bounded and continuous. The equation $L w = g$ has a bounded solution $w \in C^2(\mathbb R)$ if and only if

    $$
    \int_{\mathbb R} g\, q' \, dz = 0 ,
    $$

    and then the bounded solutions differ by multiples of $q'$.

## Depends on

- [Interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), for $q$

## Proof depends on

- [Derivative of the interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-deriv-at-interface-profile.md)
- [The interface profile solves the heteroclinic equation](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-deriv-at-deriv-interface-profile.md)
- [Integration by parts for two whole-line Sobolev functions](../../../../../distributions/distributional-derivatives/weak-differentiation-on-the-real-line/integration-by-parts-for-two-whole-line-sobolev-functions.md)

## Expansion

A good expansion factorizes $L$ and the operator obtained by exchanging the two factors, and solves $L w = g$ explicitly with the substitution $w = q' \varphi$.

## Sources

- ATLAS, [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md), for the definitions only. The main result is derived here.
