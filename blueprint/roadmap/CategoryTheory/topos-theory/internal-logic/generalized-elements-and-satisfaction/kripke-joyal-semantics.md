# The Kripke–Joyal forcing relation

Let $\mathcal E$ be an elementary topos with subobject classifier $\mathrm{true}:1\to\Omega$.

**Generalized elements.** A *generalized element* of an object $X$ at stage $U$ is an arrow
$\alpha:U\to X$ of $\mathcal E$. For an arrow $f:U'\to U$, the composite $\alpha\circ f$ is the
same element at the later stage $U'$. Generalized elements of $X\times Y$ at stage $U$ correspond to
pairs of generalized elements of $X$ and of $Y$ at stage $U$, by composing with the two projections.

**Formulas and their extensions.** The Mitchell–Bénabou language of $\mathcal E$ has the objects
of $\mathcal E$ as types. Its terms are built from variables of each type, pairing, composition
with arrows of $\mathcal E$, evaluation, membership and $\lambda$-abstraction; a term of type $X$
whose free variables have types $Y_1,\dots,Y_n$ is interpreted as an arrow
$Y_1\times\dots\times Y_n\to X$. Formulas are the terms of type $\Omega$, among them the equations
$\sigma=\tau$ between terms of the same type. Formulas are closed under $\wedge$, $\vee$,
$\Rightarrow$ and $\neg$, interpreted by the internal Heyting algebra operations of $\Omega$, and
under $\forall y$ and $\exists y$ for a variable $y$ of any type, interpreted through the right and
left adjoints to pulling back subobjects along a product projection. The *extension*
$\{x\mid\varphi(x)\}\rightarrowtail X$ of a formula $\varphi(x)$ whose only free variable $x$
has type $X$ is the subobject of $X$ classified by the interpretation $X\to\Omega$ of $\varphi$;
similarly $\{(x,y)\mid\varphi(x,y)\}\rightarrowtail X\times Y$ for two free variables, and so on.

**Forcing.** For a generalized element $\alpha:U\to X$ and a formula $\varphi(x)$ with one free
variable $x$ of type $X$, the stage $U$ *forces* $\varphi(\alpha)$, written $U\Vdash\varphi(\alpha)$,
if $\alpha$ factors through $\{x\mid\varphi(x)\}\rightarrowtail X$; equivalently, the image of
$\alpha$ is contained in $\{x\mid\varphi(x)\}$ in the lattice $\mathrm{Sub}(X)$. For generalized
elements $\alpha:U\to X$ and $\beta:U\to Y$ at a common stage, $U\Vdash\varphi(\alpha,\beta)$ means
that $\langle\alpha,\beta\rangle:U\to X\times Y$ factors through $\{(x,y)\mid\varphi(x,y)\}$, and
similarly for more free variables. For a formula $\varphi$ without free variables, interpreted by an
arrow $\varphi:1\to\Omega$, $U\Vdash\varphi$ means that the unique arrow $U\to1$ factors through the
subobject of $1$ classified by $\varphi$; in particular $1\Vdash\varphi$ if and only if
$\varphi=\mathrm{true}$. For arrows $\alpha,\beta:U\to X$, $U\Vdash\alpha=\beta$ holds exactly
when $\alpha=\beta$.

## Depends on

- [Elementary topos](../../elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §VI.5 (the Mitchell–Bénabou language, the
  interpretation of its terms and formulas, and the extension (4)); §VI.6, the definition (1) of
  forcing, its forms for several and for no free variables, and (3).
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §II.1, Definition 1.1 and (1.2)–(1.3), for generalized elements and
  their stages of definition. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
