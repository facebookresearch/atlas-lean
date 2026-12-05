# Sources for the coherent noncommutative S-unit computation

The S construction uses the full cofiber/gap diagrams and their actual ordinal restrictions. A finite-stage predicate is not substituted for the multisimplicial functor.

| Mathematical clauses | Checked settling source |
| --- | --- |
| Gap diagrams, finite flag equivalence, iterated S levels and circle-insertion maps | Blumberg–Gepner–Tabuada, Geometry & Topology17(2013), §7.1, Definitions7.1/7.5, Lemma7.3, pp789–791 |
| Exact-functor/S comparison | BGT Lemma7.16, complete proof, pp797–798 |
| Ordinal linear DG categories and representable S sequence | Robalo, Advances in Mathematics269(2015), Construction4.14, pp499–500, equation(4.18); Remark4.44, pp538–539 |
| Simplicial path contraction | Waldhausen, Algebraic K-theory of spaces, LNM1126(1985), Lemma1.5.1, printedp341; source spectrum maps in §1.3,p330 |
| Ordinary extra-degeneracy homotopy and section identity | Exact Mathlib fc4f59e, ExtraDegeneracy.homotopy and section_comp_hom, source and compiled signatures checked |
| Functorial cofibers, quotient composition and generalized-element naturality | Riehl–Verity, Elements of Infinity-Category Theory(2022), Definition4.4.5 and Proposition4.3.11/Remark4.3.12, by opposites |
| Spectral excision before affine-line localization | Bachmann–Hoyois, Astérisque425(2021), §15.1–15.2; stable correction in Lemma15.11/Remark15.12 |
| Presentable and monoidal stabilization | Shared canonical source route through HTT5.5.3.18, BGT§2.3 and Gaitsgory–Rozenblyum, VolI, ChapterI.1 §§5–6 |

## Spectral-excision comparison questions

The following assertions concern the **excisive** localization in the Bachmann–Hoyois presentation, before imposing affine-line invariance. The S-construction, cofiber and stabilization inputs in the table do not establish the four comparisons:

1. For commutative $R$, the canonical S map identifies the excisive realization of the ordinal sequence with the suspension of $r_{\operatorname{Mod}_R}$. The coefficient-wise comparison would identify the realization of $[n]\mapsto r_{K_n\otimes_R D}$ with $\Sigma r_D$ for every $D\in\operatorname{Cat}^{\mathrm{fp}}_R$.
2. For every $q\ge0$, the excisive $q$-fold S realization $E_q$ identifies canonically with $\Sigma^q r_{\operatorname{Mod}_R}$, including the identity at $q=0$.
3. Those identifications carry the one-skeleton bonding maps to the suspension identifications, with the adjoint map given by the cofiber connector in the new S direction. A collection of levelwise identifications does not by itself supply this comparison of prespectra.
4. Consequently, the spectral excision localization of the Morita-normalized **connective** K-theory presheaf $T\mapsto K(T^\omega)$ would identify with $\Sigma^\infty r_{\operatorname{Mod}_R}$ via the canonical one-skeleton-normalized object-to-K map. This asks for more than an equivalence after $\mathbb A^1$-localization.

The [thesis erratum](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/robalo15a.pdf), Proposition 0.1 and Corollary 0.2, gives a Nisnevich argument in its DG presentation. It is not a refereed identification of the above models, their $D$-valued extension, or the normalized bonding maps. Bachmann–Hoyois Lemma 15.11 identifies the stable localized projective-line object, not the connective-K prespectrum.

The different **motivic** endpoint is stated in Marco Robalo, [*K-theory and the bridge from motives to noncommutative motives*](https://sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/robalo15.pdf), *Advances in Mathematics* 269 (2015), 399–550, Theorem 4.7: the further $\mathbb A^1$-localization of $K^S$ is the noncommutative motivic unit. Bachmann–Hoyois, Theorem 15.22 and its proof (p. 90 in the dated author copy), identify the image of this motivic unit with $\mathrm{KGL}$ and construct the normed spectrum. Neither theorem identifies the earlier spectral excision localization with the unit via the specified map.
