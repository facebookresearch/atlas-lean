# Faltings's isogeny theorem for abelian varieties

For any two abelian varieties $A$ and $B$ over a number field $K$ and any prime $\ell$, the $\ell$-adic Tate-module representation $V_\ell(A)$ is semisimple and the natural map $\operatorname{Hom}_K(A, B) \otimes_{\mathbb{Z}} \mathbb{Z}_\ell \to \operatorname{Hom}_{G_K}(T_\ell A, T_\ell B)$ is an isomorphism.

**Theorem (Faltings, 1983, Satz 3 and Satz 4 — Tate conjecture for abelian varieties over number fields).** Let $K$ be a number field, let $A$ and $B$ be abelian varieties over $K$, and let $\ell$ be a prime. Let $T_\ell A = \varprojlim_n A(\overline{K})[\ell^n]$ be the $\ell$-adic Tate module and $V_\ell A = T_\ell A \otimes_{\mathbb{Z}_\ell} \mathbb{Q}_\ell$. Then:

1. (**Semisimplicity**) The continuous representation of $G_K = \operatorname{Gal}(\overline{K}/K)$ on $V_\ell A$ is semisimple.
2. (**Tate isomorphism**) The natural $\mathbb{Z}_\ell$-linear homomorphism

$$
\operatorname{Hom}_K(A, B) \otimes_{\mathbb{Z}} \mathbb{Z}_\ell \xrightarrow{\;\sim\;} \operatorname{Hom}_{G_K}(T_\ell A, T_\ell B)
$$

is an isomorphism (and tensoring with $\mathbb{Q}_\ell$ gives $\operatorname{Hom}_K(A, B) \otimes_{\mathbb{Z}} \mathbb{Q}_\ell \xrightarrow{\sim} \operatorname{Hom}_{G_K}(V_\ell A, V_\ell B)$).
3. (**Isogeny criterion**) $A$ and $B$ are $K$-isogenous if and only if $V_\ell A \cong V_\ell B$ as $G_K$-representations, if and only if their Frobenius characteristic polynomials agree at almost all places of good reduction.

## Expansion

This is an umbrella theorem proved by Faltings via Zarhin's trick, the finiteness of bounded-height abelian varieties, and Raynaud's classification of finite flat group schemes. A formalizable expansion requires:

- eventual constancy of the stable Faltings height along chains of $\ell$-power isogenies of maximal isotropic subgroups (Faltings 1983, §4; Raynaud's height-change estimate);
- finiteness of $K$-isomorphism classes in the $K$-isogeny class of $A$ (from Faltings's finiteness theorem for bounded height);
- Zarhin's trick replacing $A$ by $(A \times A^\vee)^4$ to ensure principal polarizations on every isogenous quotient;
- Tate's original reduction from finiteness of polarized isogenous quotients to semisimplicity and surjectivity on $\operatorname{Hom}_{G_K}(T_\ell A, T_\ell B)$.

## Depends on

- [Faltings's finiteness theorem for abelian varieties of bounded height](faltings-finiteness-of-bounded-height-abelian-varieties.md)
- [Homomorphisms of abelian varieties are determined by their action on Tate modules](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md)
- [The ℓ-adic map on homomorphisms of abelian varieties is injective with torsion-free cokernel](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/l-adic-homomorphisms-and-tate-modules.md)

## Proof depends on

- [Faltings's finiteness theorem for abelian varieties of bounded height](faltings-finiteness-of-bounded-height-abelian-varieties.md)
- [Raynaud's estimate for the Faltings height under isogeny](../../../abelian-varieties/heights-and-isogeny-estimates/stable-faltings-height/raynaud-isogeny-estimate/isogeny-height-estimate.md)

## Sources

- Gerd Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Inventiones Mathematicae 73 (1983), no. 3, 349–366, Satz 3 and Satz 4, <https://doi.org/10.1007/BF01388432>.
- Gerd Faltings and Gisbert Wüstholz (eds.), *Rational Points*, 3rd ed., Aspects of Mathematics E6, Vieweg, 1992, Chapter V, <https://doi.org/10.1007/978-3-322-80340-5>.
