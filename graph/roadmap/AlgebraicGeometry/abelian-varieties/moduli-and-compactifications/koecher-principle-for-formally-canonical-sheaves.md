# Koecher's principle for formally canonical sheaves

Let $X\subset T\xrightarrow{\pi}Y$ be the integral PEL model, projective toroidal
compactification and map to the minimal compactification over $B=\mathcal O_{F_0,(p)}$
with all the [level, lattice and cone hypotheses](projective-toroidal-compactifications-of-integral-pel-models.md)
of Lan's construction. In particular the image of the level away from $p$ is neat. Assume
that the endomorphism order $\mathcal O$ has **simple** rational algebra
$\mathcal O\otimes_{\mathbb Z}\mathbb Q$. Let $R$ be any $B$-algebra, not necessarily flat.

Let $\mathcal E$ be a quasi-coherent sheaf on $T$ that is **formally canonical over $R$**.
This is the following condition at each geometric point $\bar x$ of each stratum of $Y$.
Use the cusp label $(\Phi,\delta)$ of the stratum and Lan's torus torsor over $C_{\Phi,\delta}$,
with character lattice $S_\Phi$ and weight lines $\Psi(\ell)$ on $C_{\Phi,\delta}$. Write
$\widehat C$ and $\widehat\Psi(\ell)$ for the pullbacks to the completed strict local base
of the stratum at $\bar x$. There must be a quasi-coherent sheaf $E_0$ on $\widehat C$ such that:

- For every cone $\sigma\in\Sigma_\Phi$ contained in the positive definite locus, the pullback
  of $\mathcal E$ to the corresponding open formal chart over this base is, as an
  $\mathcal O_{\widehat C}$-module,

    $$\widehat{\bigoplus}_{\ell\in\sigma^\vee}
    \left(\widehat\Psi(\ell)\otimes_{\mathcal O_{\widehat C}}E_0\right),\qquad
    \sigma^\vee=\{\ell\in S_\Phi:\langle\ell,y\rangle\ge 0\text{ for every }y\in\sigma\}.$$

  Here the chart is the open part for $\sigma$ in the completion along the union of strata
  for cones in the positive definite locus; the sum is completed for this formal structure.
- $E_0$ has a finite exhaustive filtration whose successive quotients are pullbacks from
  $\operatorname{Spec}B$ of sheaves associated to finite $R$-modules.

**Theorem.** For every open $V\subseteq Y$, put $U=V\cap X$ and $W=\pi^{-1}(V)$. If
$\dim M_H\ne 1$ or $V\setminus U=\varnothing$, restriction is a bijection

$$\Gamma(W,\mathcal E|_W)\longrightarrow\Gamma(U,\mathcal E|_U).$$

The dimension here is that of the characteristic-zero moduli scheme $M_H$, not of the
integral model. When this dimension is one and $V$ meets the boundary, the theorem makes
no assertion.

## Depends on

- [Projective toroidal compactifications of integral PEL models](projective-toroidal-compactifications-of-integral-pel-models.md), for the models, the level, the cone collection and the morphism to the minimal compactification

## Proof depends on

- [Projective toroidal compactifications of integral PEL models](projective-toroidal-compactifications-of-integral-pel-models.md),
  for the compactification and its completed strata (part 4)

## Expansion

Separate the comparison over the completion of the minimal model along a stratum,
the vanishing of negative coefficients for a rank-one character lattice and positive-dimensional
fibres of the cusp parameter space, and the extension argument for formally canonical sheaves.

## Sources

- K.-W. Lan, [*Integral models of toroidal compactifications with projective cone decompositions*](https://www.kwlan.org/articles/cpt-ram-nbl.pdf),
  IMRN 2017, no. 11, 3237–3280, author's corrected compilation: §1 (p. 4), Construction 3.12,
  Lemma 4.1 and its notation, Construction 4.5, (4.20), Proposition 5.1, Theorem 6.1(2)–(4),
  Proposition 8.4, Definition 8.5 (canonical case), Theorem 8.7, (8.8) and Remark 8.9.
- K.-W. Lan, [*Arithmetic compactifications of PEL-type Shimura varieties*](https://www.kwlan.org/articles/cpt-PEL-type-thesis-revision.pdf),
  Harvard PhD thesis (2008), revision of 14 March 2021: Definitions 6.1.1.8 and 6.2.5.6
  (dual monoid and positive definite locus).
