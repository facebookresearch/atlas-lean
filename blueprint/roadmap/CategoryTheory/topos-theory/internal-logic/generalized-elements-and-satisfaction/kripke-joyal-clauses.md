# The Kripke–Joyal clauses for connectives and quantifiers

Let $\mathcal E$ be an elementary topos, let $\alpha:U\to X$ be a generalized element of an object
$X$, and let $\varphi(x)$ and $\psi(x)$ be formulas of the Mitchell–Bénabou language of
$\mathcal E$ with a free variable $x$ of type $X$. Write $\Vdash$ for the Kripke–Joyal forcing
relation. Then:

- (i) $U\Vdash\varphi(\alpha)\wedge\psi(\alpha)$ if and only if $U\Vdash\varphi(\alpha)$ and
  $U\Vdash\psi(\alpha)$;
- (ii) $U\Vdash\varphi(\alpha)\vee\psi(\alpha)$ if and only if there are arrows $p:V\to U$ and
  $q:W\to U$ such that the induced arrow $V+W\to U$ is an epimorphism, $V\Vdash\varphi(\alpha p)$
  and $W\Vdash\psi(\alpha q)$;
- (iii) $U\Vdash\varphi(\alpha)\Rightarrow\psi(\alpha)$ if and only if, for every arrow
  $p:V\to U$ with $V\Vdash\varphi(\alpha p)$, also $V\Vdash\psi(\alpha p)$;
- (iv) $U\Vdash\neg\varphi(\alpha)$ if and only if, for every arrow $p:V\to U$ with
  $V\Vdash\varphi(\alpha p)$, the object $V$ is initial.

For a formula $\varphi(x,y)$ with an additional free variable $y$ of type $Y$:

- (v) $U\Vdash\exists y\,\varphi(\alpha,y)$ if and only if there are an epimorphism $p:V\to U$
  and a generalized element $\beta:V\to Y$ with $V\Vdash\varphi(\alpha p,\beta)$;
- (vi) $U\Vdash\forall y\,\varphi(\alpha,y)$ if and only if, for every object $V$, every arrow
  $p:V\to U$ and every generalized element $\beta:V\to Y$, $V\Vdash\varphi(\alpha p,\beta)$;
- (vi′) $U\Vdash\forall y\,\varphi(\alpha,y)$ if and only if
  $U\times Y\Vdash\varphi(\alpha\pi_1,\pi_2)$, where $\pi_1:U\times Y\to U$ and
  $\pi_2:U\times Y\to Y$ are the projections.

By clause (ii), a disjunction is forced at $U$ exactly when $U$ is covered, through an epimorphism
from a coproduct, by two stages that force the two disjuncts; this is the intuitionistic reading of
disjunction.

## Depends on

- [The Kripke–Joyal forcing relation](kripke-joyal-semantics.md)
- [The Mitchell–Bénabou language of a topos](mitchell-benabou-language.md)
- [Elementary topos](../../elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §VI.6, Theorem 1, clauses (i)–(vi) and (vi′), and its
  proof.
