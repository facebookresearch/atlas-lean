# The Mitchell–Bénabou language of a topos

Let $\mathcal E$ be an elementary topos with subobject classifier $\mathrm{true}:1\to\Omega$. The
**Mitchell–Bénabou language** of $\mathcal E$ has the objects of $\mathcal E$ as types and, for each
type $X$, variables of type $X$. Its terms, each with a source $U$ (the product of the types of its
free variables) and an interpretation $U\to X$ when its type is $X$, are given by the following
clauses:

- a variable $x$ of type $X$ is a term interpreted by $\mathrm{id}_X$;
- terms $\sigma:U\to X$ and $\tau:V\to Y$ give the term $\langle\sigma,\tau\rangle$ of type $X\times Y$,
  interpreted by $\langle\sigma p,\tau q\rangle:W\to X\times Y$, where $W$ is the source formed from
  the free variables of both, with projections $p:W\to U$ and $q:W\to V$;
- terms $\sigma,\tau$ of type $X$ give the term $\sigma=\tau$ of type $\Omega$, interpreted by
  $\delta_X\circ\langle\sigma p,\tau q\rangle$, with $\delta_X:X\times X\to\Omega$ the characteristic
  map of the diagonal;
- an arrow $f:X\to Y$ and a term $\sigma$ of type $X$ give the term $f\circ\sigma$ of type $Y$;
- terms $\theta$ of type $Y^X$ and $\sigma$ of type $X$ give the term $\theta(\sigma)$ of type $Y$,
  interpreted through evaluation $Y^X\times X\to Y$;
- terms $\sigma$ of type $X$ and $\tau$ of type $\Omega^X$ give the term $\sigma\in\tau$ of type
  $\Omega$, interpreted through evaluation $X\times\Omega^X\to\Omega$;
- a variable $x$ of type $X$ and a term $\sigma:X\times U\to Z$ give the term $\lambda x\,\sigma$ of type
  $Z^X$, interpreted by the exponential transpose $U\to Z^X$.

The terms of type $\Omega$ are the **formulas**. The connectives $\wedge$, $\vee$, $\Rightarrow$ and
$\neg$ are interpreted by composing with the internal Heyting algebra operations of $\Omega$. For a
formula $\varphi(x,y)$, $\forall x\,\varphi(x,y)$ and $\exists x\,\varphi(x,y)$ are interpreted by
$\forall_p\circ\lambda x\,\varphi(x,y)$ and $\exists_p\circ\lambda x\,\varphi(x,y)$, where
$\forall_p,\exists_p:PX\to P1=\Omega$ are the internal adjoints of $P(p)$ for $p:X\to1$. The
**extension** $\{(x,y)\mid\varphi(x,y)\}\rightarrowtail X\times Y$ is the subobject classified by the
interpretation of $\varphi$, so that, with $\pi:X\times Y\to Y$ the projection,
$\{y\mid\forall x\,\varphi\}=\forall_\pi\{(x,y)\mid\varphi\}$ and
$\{y\mid\exists x\,\varphi\}=\exists_\pi\{(x,y)\mid\varphi\}$. A formula is **universally valid** in
$\mathcal E$ if its interpretation factors through $\mathrm{true}$, that is, if its extension is the
whole of its source.

## Depends on

- [Elementary topos](../../elementary-toposes/is-topos.md)
- [Subobject lattices in a topos are Heyting algebras](heyting-algebra-of-subobjects.md)
- [Quantifiers as adjoints to pullback](quantifiers-as-adjoints.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §VI.5, the inductive clauses for terms and their interpretation,
  the interpretation of the connectives and quantifiers, the extension (4), (5)–(6), and universal
  validity.
