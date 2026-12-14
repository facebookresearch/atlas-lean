# Formal objects of a category fibered in groupoids

Let $S$ be a locally Noetherian scheme and let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids.

A **formal object** $\xi=(R,\xi_n,f_n)$ of $\mathcal{X}$ consists of a Noetherian complete local $S$-algebra $R$, with maximal ideal $\mathfrak{m}_R$, a family of objects $\xi_n$ indexed by the power-quotient index $n$ over $\operatorname{Spec}(R/\mathfrak{m}_R^n)$, and arrows $f_n \colon \xi_n \to \xi_{n+1}$ over

$$
\operatorname{Spec}(R/\mathfrak{m}_R^n)
\longrightarrow
\operatorname{Spec}(R/\mathfrak{m}_R^{n+1}),
$$

such that $R/\mathfrak{m}_R$ is a field of finite type over $S$.

For formal objects $\xi=(R,\xi_n,f_n)$ and $\eta=(T,\eta_n,g_n)$, with $\mathfrak{m}_T$ the maximal ideal of $T$, a **morphism of formal objects** $a \colon \xi \to \eta$ is a family of arrows $a_n \colon \xi_n \to \eta_n$ such that, for every index $n$,

$$
a_{n+1} \circ f_n = g_n \circ a_n.
$$

Applying $p$ gives compatible morphisms $\operatorname{Spec}(R/\mathfrak{m}_R^n) \to \operatorname{Spec}(T/\mathfrak{m}_T^n)$ and hence a morphism $a_0 \colon \operatorname{Spec}(R) \to \operatorname{Spec}(T)$ over $S$. The morphism $a$ is said to **lie over** $a_0$.

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Definition [Tag 07X4](https://stacks.math.columbia.edu/tag/07X4).
