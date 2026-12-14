# Re-embedding an affine scheme so that its projective closure is smooth

An algorithm re-embeds an affine scheme of finite type over $\mathbb{Z}$ with smooth generic fibre in an affine space so that the projective closure of the generic fibre is smooth.

There is an algorithm that, given an affine scheme $U$ of finite type over $\mathbb{Z}$ whose generic fibre $U_{\mathbb{Q}}$ is smooth over $\mathbb{Q}$, constructs $n \in \mathbb{Z}_{>0}$ and a closed immersion $U \hookrightarrow \mathbb{A}^n_{\mathbb{Z}}$ such that the projective closure of $U_{\mathbb{Q}}$ in $\mathbb{P}^n_{\mathbb{Q}}$ is smooth.

## Proof sketch

Embed $U$ in some $\mathbb{A}^m_{\mathbb{Z}}$, let $X$ be its closure in $\mathbb{P}^m_{\mathbb{Z}}$ and $H = X - U$. Resolution of singularities gives a coherent ideal sheaf on $X_{\mathbb{Q}}$ supported in $H_{\mathbb{Q}}$ whose blowup is smooth; taking its inverse image under restriction to the generic fibre gives an ideal sheaf $\mathcal I$ on $X$, which is the unit ideal on $U$ and does not require $X$ to be flat over $\mathbb Z$ whose blowup $\pi\colon X' \to X$ has smooth generic fibre. With $E$ the exceptional divisor, $-E$ is ample relative to $\pi$ (EGA II, 8.1.8), so for large $d$ the divisor $d\pi^*H - E$ is ample with support $\pi^{-1}(H)$ (EGA II, 4.4.10 (ii)); a multiple of it gives a closed immersion $X' \hookrightarrow \mathbb{P}^n_{\mathbb{Z}}$ with $X' \cap \mathbb{A}^n_{\mathbb{Z}} = \pi^{-1}(U) \simeq U$. All these constructions can be made effective.

## Depends on

- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Resolution of singularities of quasi-projective varieties](../../birational-geometry/resolution-of-singularities/resolution-of-singularities-of-quasi-projective-varieties.md)

## Expansion

The linked resolution theorem for integral quasi-projective varieties does not by itself give the effective blowup along a boundary-supported ideal for the full scheme input. Separate that relative resolution step and the effective use of the relative ampleness and projective embedding criteria (EGA II, 8.1.8 and 4.4.10(ii)) in Poonen’s argument.

## Sources

- B. Poonen, "Automorphisms mapping a point into a subvariety", *Journal of Algebraic Geometry* 20(4):785–794, 2011, doi:[10.1090/S1056-3911-2011-00543-2](https://doi.org/10.1090/S1056-3911-2011-00543-2); read as arXiv:0902.3571v1 ([arXiv](https://arxiv.org/abs/0902.3571v1)), whose numbering is used: Lemma 4.2 with its proof.
