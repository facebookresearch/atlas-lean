# Strong approximation for SL₂ and adelic factorization of GL₂(𝔸_ℚ)

By strong approximation for $\mathrm{SL}_2$ over $\mathbb{Q}$, for every compact open congruence subgroup $K_0(N) \subset \mathrm{GL}_2(\widehat{\mathbb{Z}})$ the group $\mathrm{GL}_2(\mathbb{A}_\mathbb{Q})$ factors as $\mathrm{GL}_2(\mathbb{Q})\,\mathrm{GL}_2^+(\mathbb{R})\,K_0(N)$ with intersection $\Gamma_0(N)$.

Let $\mathbb{A}_\mathbb{Q} = \mathbb{R} \times \mathbb{A}_{\mathbb{Q}, f}$ be the adele ring of $\mathbb{Q}$, and for an integer $N \ge 1$ define the compact open congruence subgroup

$$K_0(N) = \prod_{p} K_0(N)_p \subset \mathrm{GL}_2(\widehat{\mathbb{Z}}), \qquad K_0(N)_p = \left\{\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z}_p) : c \in N\mathbb{Z}_p\right\},$$

so that $K_0(N)_p = \mathrm{GL}_2(\mathbb{Z}_p)$ for all primes $p \nmid N$. Let $\mathrm{GL}_2^+(\mathbb{R})$ be the subgroup with $\det g > 0$ and $\Gamma_0(N) \subset \mathrm{SL}_2(\mathbb{Z})$ be the subgroup with $N \mid c$.

**Theorem (Strong approximation for $\mathrm{SL}_2$ and adelic factorization of $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$).**

1. **Strong approximation for $\mathrm{SL}_2$.** The image of $\mathrm{SL}_2(\mathbb{Q}) \cdot \mathrm{SL}_2(\mathbb{R})$ is dense in $\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}})$; equivalently, $\mathrm{SL}_2(\mathbb{Q})$ is dense in $\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}, f})$. Consequently, for every open subgroup $U \subset \mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}, f})$,

    $$\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}}) = \mathrm{SL}_2(\mathbb{Q})\,\mathrm{SL}_2(\mathbb{R})\,U.$$

2. **Adelic factorization of $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$.** Because $\det(K_0(N)) = \widehat{\mathbb{Z}}^\times$ and $\mathbb{A}_\mathbb{Q}^\times$ factors as $\mathbb{Q}^\times \mathbb{R}_{>0} \widehat{\mathbb{Z}}^\times$, for every integer $N \ge 1$ one has

    $$\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}}) = \mathrm{GL}_2(\mathbb{Q})\,\mathrm{GL}_2^+(\mathbb{R})\,K_0(N),$$

    and the intersection of $\mathrm{GL}_2(\mathbb{Q})$ with $\mathrm{GL}_2^+(\mathbb{R}) K_0(N)$ is $\Gamma_0(N)$.

Hypotheses and boundaries: strong approximation holds for a simply connected semisimple $K$-group $G$ with respect to a set of places $S$ only when $G_S = \prod_{v \in S} G(K_v)$ is noncompact on every $K$-simple factor (Kneser–Platonov theorem); over a general number field $K$ with narrow class number $h_K^+ > 1$ (e.g. $K = \mathbb{Q}(\sqrt{3})$ where $h_K = 1$ and $h_K^+ = 2$), $\mathrm{GL}_2(\mathbb{A}_K)$ splits into $h_K^+$ double cosets indexed by the narrow class group, the quotient of $\mathbb{A}_K^\times$ by $K^\times (K_\infty^\times)^0 \widehat{\mathcal{O}}_K^\times$, where $(K_\infty^\times)^0$ is the identity component of $K_\infty^\times$.

## Depends on

- [Exists global Points mul mem level One rat](../../../NumberTheory/not-yet-classified/rational-strong-approximation/exists-global-points-mul-mem-level-one-r.md), for level-one rational strong approximation on $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$
- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-points-of-reductive-groups.md), for adelic points and maximal compact subgroups of reductive groups

## Proof depends on

- [Exists global Points mul mem level One rat](../../../NumberTheory/not-yet-classified/rational-strong-approximation/exists-global-points-mul-mem-level-one-r.md), for the rational approximation step at level $1$
- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-points-of-reductive-groups.md), for the determinant decomposition $\mathbb{A}_\mathbb{Q}^\times$ factors as $\mathbb{Q}^\times \mathbb{R}_{>0} \widehat{\mathbb{Z}}^\times$

## Sources

- S. S. Gelbart, *Automorphic Forms on Adele Groups*, Annals of Mathematics Studies 83, Princeton University Press, 1975, §3.A, Lemma 3.1, pp. 42–44 ([DOI](https://doi.org/10.1515/9781400881611)).
- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §3.3 (Strong approximation and automorphic forms) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
- V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press, 1994, Chapter 7, §7.4, Theorem 7.12 ([DOI](https://doi.org/10.1016/C2009-0-22186-4)).
