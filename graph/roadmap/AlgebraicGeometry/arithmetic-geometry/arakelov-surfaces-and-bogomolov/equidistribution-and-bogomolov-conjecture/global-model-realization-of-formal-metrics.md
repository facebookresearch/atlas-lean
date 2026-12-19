# Global-model realization of formal metrics

Let $K$ be a number field with [ring of integers](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) $O_K$, let $v$ be a non-archimedean place of $K$, let $K_v$ be its completion, and let $X$ be a projective variety over $K$. Write $X_v^{\mathrm{an}}$ for the [Berkovich analytification](../../../nonarchimedean-geometry/berkovich-spaces/berkovich-analytification-of-schemes.md) of $X_{K_v}$. Every formal metric on the trivial line bundle $\mathcal O_{X_v^{\mathrm{an}}}$ is induced by a global projective $O_K$-model $(\mathcal X,\mathcal M)$ of $(X,\mathcal O_X)$, meaning that $\mathcal X$ is an integral scheme projective and flat over $O_K$ with generic fibre $X$, and $\mathcal M$ is a [line bundle](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md) on $\mathcal X$ whose restriction to $X$ is isomorphic to $\mathcal O_X$. Consequently, every [model function](model-functions.md) on $X_v^{\mathrm{an}}$ is induced by a global projective $O_K$-model.

## Depends on

- [Berkovich analytification of a scheme of locally finite type](../../../nonarchimedean-geometry/berkovich-spaces/berkovich-analytification-of-schemes.md)
- [Model functions on a compact strictly analytic Berkovich space](model-functions.md)
- [Line Bundle](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Admissible formal model and Raynaud generic fiber](../../../nonarchimedean-geometry/skeletons-and-semistable-models/admissible-formal-model-and-generic-fiber.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)

## Proof depends on

None.

## Expansion

Define a formal $O_{K_v}$-model of $X_v^{\mathrm{an}}$: an [admissible formal $O_{K_v}$-scheme](../../../nonarchimedean-geometry/skeletons-and-semistable-models/admissible-formal-model-and-generic-fiber.md) with generic fibre $X_v^{\mathrm{an}}$ (Yuan, §5.3, referring to Raynaud and to Bosch and Lütkebohmert).

Define the formal metric on a line bundle over $X_v^{\mathrm{an}}$ induced by a formal $O_{K_v}$-model (used without definition in Yuan, §5.3, citing Gubler).

Define admissible formal blowing-ups of an admissible formal $O_{K_v}$-scheme (used without definition in Yuan, proof of Lemma 5.5, citing Bosch and Lütkebohmert).

Prove that, for any two formal $O_{K_v}$-models $\mathfrak X_1$ and $\mathfrak X_2$ of $X_v^{\mathrm{an}}$, there exist a formal $O_{K_v}$-model $\mathfrak X'$ and admissible formal blowing-ups $\mathfrak X'\to\mathfrak X_1$ and $\mathfrak X'\to\mathfrak X_2$, both inducing isomorphisms over $X_v^{\mathrm{an}}$ (used without proof in Yuan, proof of Lemma 5.5, citing Bosch and Lütkebohmert, Theorem 4.1).

Prove that every coherent ideal sheaf on the completion of a projective $O_{K_v}$-scheme along its special fibre is the completion of a coherent ideal sheaf on the scheme (used without proof in Yuan, proof of Lemma 5.5, citing EGA III, §5).

Prove that every line bundle on the completion of a projective $O_{K_v}$-scheme along its special fibre is the completion of a line bundle on the scheme (used without proof in Yuan, proof of Lemma 5.5, citing EGA III, §5).

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, <https://doi.org/10.1007/s00222-008-0127-9>; arXiv copy, <https://arxiv.org/abs/math/0612424>, §5.3, “Model Functions,” Lemma 5.5 and the preceding discussion of global projective models.
- S. Bosch and W. Lütkebohmert, *Formal and rigid geometry. I. Rigid spaces*, Mathematische Annalen 295 (1993), no. 2, 291–317, Theorem 4.1.
- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique III*, Publications Mathématiques de l'IHÉS 11 (1961), §5.
