# Serre's homological characterization of regular local rings

Let $(R, \mathfrak m, \kappa)$ be a Noetherian local ring. The following are equivalent:

1. the residue field $\kappa$ has finite [projective dimension](projective-dimension.md) as an
   $R$-module;
2. $R$ has finite [global dimension](global-dimension.md);
3. $R$ is a [regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md).

When they hold, the global dimension of $R$ equals $\dim R = \dim_\kappa \mathfrak m/\mathfrak m^2$.

## Proof sketch

(2) implies (1) at once. From (1), the projective dimension of $\kappa$ is at least
$\dim_\kappa \mathfrak m/\mathfrak m^2$ and at most $\dim R$, which forces regularity. Conversely,
over a regular local ring $R$ of dimension $d$ the residue field is the quotient by a regular
system of parameters, a regular sequence of length $d$, so it has projective dimension $d$; more
generally every finitely generated module of depth $e$ has a finite free resolution of length
$d - e$, because $R$ is Cohen–Macaulay and its maximal Cohen–Macaulay modules are free. Since the
global dimension is computed on cyclic modules, it is at most $d$.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: Noetherian rings; local rings. It also links, under Proof depends on, the results its proof uses that have no page of their own: the lower bound $\operatorname{pd}_R \kappa \ge \dim_\kappa \mathfrak m/\mathfrak m^2$ (Stacks Lemma 10.110.3); the upper bound $\operatorname{pd}_R \kappa \le \dim R$ when finite (Stacks Lemma 10.110.4); that maximal Cohen–Macaulay modules over a regular local ring are free (Stacks Lemma 10.106.6); the resolution of a module of depth $e$ by a maximal Cohen–Macaulay syzygy after $d - e$ steps (Stacks Lemma 10.104.9).

## Depends on

- [Global dimension of a ring](global-dimension.md)
- [Regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md)
- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)

## Proof depends on

- [Projective dimension of the quotient by a regular sequence](projective-dimension-regular-quotient.md)
- [Every regular local ring is Cohen-Macaulay](../../local-rings/regular-local-rings/regular-local-cohen-macaulay.md)
- [The depth of a nonzero finitely generated module over a Noetherian local ring is at most its dimension](../../local-rings/depth-and-regular-sequences/depth-at-most-dimension.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.110 (Regular rings and global dimension), Proposition 10.110.1,
  Lemmas 10.110.3 and 10.110.4 and Proposition 10.110.5, <https://stacks.math.columbia.edu/tag/065U>.
