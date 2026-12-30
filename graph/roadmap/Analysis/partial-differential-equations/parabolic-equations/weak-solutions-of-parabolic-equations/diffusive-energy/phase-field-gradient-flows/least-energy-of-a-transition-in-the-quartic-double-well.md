# Least energy of a transition in the quartic double well

Let $F(s) = \frac14 (s^2 - 1)^2$, let $q(z) = \tanh(z / \sqrt 2)$ be the [interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), and let $c_0 = \int_{-1}^1 \sqrt{2 F(s)}\, ds = \frac{2 \sqrt 2}{3}$. Every locally absolutely continuous function $v \colon \mathbb R \to \mathbb R$ with $v(z) \to \pm 1$ as $z \to \pm \infty$ satisfies

$$
\int_{\mathbb R} \Bigl( \frac12 (v')^2 + F(v) \Bigr) dz \ge c_0 ,
$$

where the left side may be infinite. Equality holds exactly for the translates $z \mapsto q(z - a)$, $a \in \mathbb R$, of the interface profile.

## Depends on

- [Interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), for $q$
- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md), for the quartic potential
- [Modica–Mortola sharp-interface Gamma-convergence](modica-mortola-sharp-interface-gamma-convergence.md), for the constant $c_0$

## Proof depends on

- [Derivative of the interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-deriv-at-interface-profile.md)
- [The interface profile tends to the tumour phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-top.md)
- [The interface profile tends to the host phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-bot.md)
- [Equipartition of energy along the profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/deriv-interface-profile-sq.md), for equality at the translates of $q$
- [Value of the surface tension](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/surface-tension-eq.md), for the value of $c_0$
- [Picard–Lindelöf theorem with an explicit existence interval](../../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md), for the uniqueness of the minimizers up to translation

## Expansion

A good expansion completes a square in the integrand, and solves the equation that holds in the case of equality.

## Related topics

- [Uniqueness of the interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/eq-interface-profile.md): the profile as the only solution of $\phi'' = F'(\phi)$ with these limits and $\phi(0) = 0$
- [Coexistence, width and tension of a planar interface](binary-fluid-demixing/planar-interface.md)

## Sources

- ATLAS, [Interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), for the definition only. The main result is derived here.
