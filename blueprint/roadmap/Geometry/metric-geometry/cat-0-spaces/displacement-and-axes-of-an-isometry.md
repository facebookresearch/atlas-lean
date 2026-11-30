# Displacement and axes of an isometry

Let $g$ be a bijective isometry of a nonempty complete CAT(0) metric space $X$. How far does it move a point, and does some point move least? Write $D(x)=d(x,gx)$, $L=\inf_{x\in X}D(x)$, and $M=\{x:D(x)=L\}$. An attained zero means that $g$ fixes a point of $X$ (*elliptic*); an attained positive value makes $g$ *axial*. If the infimum is not attained, the isometry is *parabolic*, even if $L>0$. Use Euclidean triangle comparison, equivalent in a geodesic metric space to the quadrilateral condition by Sato's Theorem 1.1.

An axis is an isometric copy of the entire real line on which $g$ acts by a nonzero translation. Preserving a line is not enough: a reflection preserves its line but has a fixed point. An ideal point, in contrast to a point of $X$, is a class of unit-speed rays, two rays being equivalent when their distance at equal times is bounded over all forward time.

## Expansion

- Displacement is 2-Lipschitz and convex on every affinely parametrised geodesic segment; its lowest level $M$ is closed and convex, possibly empty.
- If $g^m$ fixes a point of $X$ for some nonzero integer $m$, then $g$ fixes a point of $X$, not necessarily the same one.
- A positive attained infimum is equivalent to the existence of an axis; the translation magnitude is $L$, the axes cover exactly $M$, and axes oriented by the forward translation are parallel.
- If closed metric balls are compact and $M$ is empty, a minimising sequence escapes with bounded displacement and $g$ fixes at least one ideal point, not necessarily a unique one.

## Depends on

- [CAT(0) metric spaces](is-catzero.md)
- [Distance-realising segments](../geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Geodesic rays parametrised by arclength](../cocompact-cat-0-spaces-are-almost-geodesically-c/is-geodesic-ray-from.md)

## Proof depends on

- [Local geodesics with specified speed](../geodesics-in-metric-spaces/is-geodesic-on-with-speed.md): the local condition at a join; global minimisation here uses CAT(0) comparison.

## Sources

- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), 2026–27, pp. 332–334 (distance convexity, Proposition 3.62 and Corollary 3.63), pp. 336–337 (translation length and Proposition 3.69 on axes), §3.7.1 and Exercise E.58, p. 346.
- B. Duchesne, [*Groups and Amenability*, “Amenability and non-positive curvature”](https://www.imo.universite-paris-saclay.fr/~bruno.duchesne/enseignement/groups_and_amenability/amenability-and-non-positive-curvature.html), Proposition 4.4, Lemma 4.7, Lemma and Proposition 4.9: convex distance, the midpoint construction and the invariant end of nested sublevels.
- K. Fujiwara, T. Shioya and S. Yamagata, [*Parabolic isometries of CAT(0) spaces and CAT(0) dimensions*](https://arxiv.org/pdf/math/0308274), §§3.1–3.2, printed pp. 868–870 (PDF pp. 8–10), especially Proposition 3.1 and the product example following it.
- Y. Wu, [*Translation Lengths of Parabolic Isometries of CAT(0) Spaces and Their Applications*](https://archive.ymsc.tsinghua.edu.cn/pacm_download/400/9484-s12220-017-9824-1.pdf), p. 376 (PDF p. 2): horizontal motion in the upper half-plane with and without a translation factor.
- T. Sato, [*An alternative proof of Berg and Nikolaev’s characterization of CAT(0)-spaces via quadrilateral inequality*](https://www.math.kyoto-u.ac.jp/preprint/2008/08sato.pdf), Theorem 1.1 and §2, preprint pp. 1–3 (the CAT(0) convention).
