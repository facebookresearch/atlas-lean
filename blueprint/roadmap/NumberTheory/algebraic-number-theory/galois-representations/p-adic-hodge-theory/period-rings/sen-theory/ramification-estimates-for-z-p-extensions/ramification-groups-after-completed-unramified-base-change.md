# Ramification groups after completed unramified base change

This node is still to be broken down. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field $k$ is perfect of characteristic $p$, and $L/K$ a totally ramified finite Galois extension with group $G$. Fix a separable closure $K^s$ of $K$ containing $L$, let $K^{\mathrm{ur}}$ be the maximal unramified extension of $K$ in $K^s$, $K' = \widehat{K^{\mathrm{ur}}}$ its completion and $L' = LK'$. Then $L$ and $K^{\mathrm{ur}}$ are linearly disjoint over $K$, restriction to $L$ is an isomorphism $\operatorname{Gal}(L'/K') \cong \operatorname{Gal}(L/K) = G$, the residue field of $K'$ is algebraically closed, and under this isomorphism the ramification groups of $L'/K'$ are those of $L/K$, in the lower numbering of [Ramification groups of local fields](../../../../../discriminants-ramification/ramification-groups-of-local-fields.md) and hence in the upper numbering of [Upper numbering of ramification groups](../../../../../discriminants-ramification/upper-numbering-of-ramification-groups.md): an element $x$ generating $\mathcal{O}_L$ as an $\mathcal{O}_K$-algebra also generates $\mathcal{O}_{L'}$ as an $\mathcal{O}_{K'}$-algebra. This is Fontaine–Ouyang's Lemma 1.84.

## Depends on

- [Ramification groups of local fields](../../../../../discriminants-ramification/ramification-groups-of-local-fields.md), for the groups $G_i$
- [Upper numbering of ramification groups](../../../../../discriminants-ramification/upper-numbering-of-ramification-groups.md), for the groups $G^v$

## Proof depends on

- [Ramification groups of local fields](../../../../../discriminants-ramification/ramification-groups-of-local-fields.md), for $s \in G_i \iff v_L(s(x) - x) \ge i + 1$ when $x$ generates $\mathcal{O}_L$, applied to $L/K$ and to $L'/K'$
- [Monogenicity of extensions with separable residue field extension](../../../../../../../RingTheory/ramification/monogenic-extensions-of-discrete-valuation-rings/exists-adjoin-eq-top-of-separable-residu.md), for the generator $x$
- the steps listed under Expansion

## Expansion

A good expansion states and links:

1. a totally ramified finite extension $L/K$ and the maximal unramified extension $K^{\mathrm{ur}}$ are linearly disjoint over $K$, so that $\operatorname{Gal}(LK^{\mathrm{ur}}/K^{\mathrm{ur}}) \cong \operatorname{Gal}(L/K)$;
2. the completion $K' = \widehat{K^{\mathrm{ur}}}$ is a complete discretely valued field with the same value group as $K$ and residue field the separable closure of $k$, algebraically closed as $k$ is perfect, and $L' = L \otimes_K K'$ is a field with $\operatorname{Gal}(L'/K') \cong G$;
3. for a uniformizer $x$ of $L$, whose minimal polynomial over $K$ is Eisenstein and stays Eisenstein over $K'$, $\mathcal{O}_{L'} = \mathcal{O}_{K'}[x]$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, setting, p. 32; Lemma 1.84 with its proof, p. 33.
