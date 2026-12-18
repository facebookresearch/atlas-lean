# Formal objects of a category fibered in groupoids

Fix a locally Noetherian base scheme $S$ and a category fibered in groupoids $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$.

A *formal object* of $\mathcal{X}$ is a triple $\xi=(R,(\xi_n)_{n\ge 1},(f_n)_{n\ge 1})$ given by the following data: a [complete](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md) [Noetherian](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md) [local](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md) $S$-algebra $(R,\mathfrak{m}_R)$ whose [residue field](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) $R/\mathfrak{m}_R$ is of finite type over $S$; for each integer $n \ge 1$, an object $\xi_n$ of the fiber category over $\operatorname{Spec}(R/\mathfrak{m}_R^n)$; and arrows $f_n \colon \xi_n \to \xi_{n+1}$ of $\mathcal{X}$ covering the canonical closed immersions

$$
\operatorname{Spec}(R/\mathfrak{m}_R^n) \longrightarrow \operatorname{Spec}(R/\mathfrak{m}_R^{n+1}).
$$

Given two formal objects $\xi=(R,\xi_n,f_n)$ and $\eta=(T,\eta_n,g_n)$ with [maximal ideals](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md) $\mathfrak{m}_R \subset R$ and $\mathfrak{m}_T \subset T$, a *morphism of formal objects* $a \colon \xi \to \eta$ consists of arrows $a_n \colon \xi_n \to \eta_n$ in $\mathcal{X}$ (for all $n \ge 1$) commuting with the transition maps, i.e.,

$$
a_{n+1} \circ f_n = g_n \circ a_n.
$$

Under the structural functor $p$, the arrows $a_n$ project to a compatible system $\operatorname{Spec}(R/\mathfrak{m}_R^n) \to \operatorname{Spec}(T/\mathfrak{m}_T^n)$, inducing an $S$-morphism $a_0 \colon \operatorname{Spec}(R) \to \operatorname{Spec}(T)$ over which $a$ is said to *lie*.

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md)
- [Adically complete modules](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md)
- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Maximal ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)

## Proof depends on

None.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Definition [Tag 07X4](https://stacks.math.columbia.edu/tag/07X4).
