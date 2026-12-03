# Étaleness through the fibres

This node is still to be broken down: the statement is precise, but no settling source for it has
been read (see Expansion).

Let $S$ be a scheme, $X$ and $Y$ schemes locally of finite presentation over $S$ and
$f \colon X \to Y$ a flat morphism over $S$. Then $f$ is étale at a point $x$ of a fibre $X_s$ if
and only if $f_s \colon X_s \to Y_s$ is étale at $x$.

**Proof sketch.** On affine opens $\operatorname{Spec} B \to \operatorname{Spec} A$ around $x$ and $y = f(x)$, with
primes $\mathfrak q$ and $\mathfrak p$, both $f$ and its base change $f_s$ are flat and of finite
presentation, so by [étaleness of a flat algebra at a prime](../../../RingTheory/algebras-and-differentials/the-tale-locus/is-etale-at-iff-map-eq-of-flat.md)
each is étale at $x$ exactly when $\kappa(x) / \kappa(y)$ is finite separable and the maximal ideal of
$\mathcal{O}_{Y,y}$, respectively of $\mathcal{O}_{Y_s,y}$, generates that of the local ring at $x$;
the two conditions agree, as the local rings of $X_s$ and $Y_s$ are those of $X$ and $Y$ modulo the
maximal ideal of $\mathcal{O}_{S,s}$.

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  étaleness
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md), for flatness

## Proof depends on

- [Étaleness of a flat algebra at a prime](../../../RingTheory/algebras-and-differentials/the-tale-locus/is-etale-at-iff-map-eq-of-flat.md)
- [Étaleness at a prime through the fibres](../../../RingTheory/algebras-and-differentials/the-tale-locus/is-etale-at-iff-is-etale-at-fiber.md),
  the ring form of this statement at one point, on affine opens around $x$ and $f(x)$

## Expansion

A good expansion cites a source that states this relative form, for a flat morphism $f \colon X \to
Y$ over $S$ and its base change $f_s \colon X_s \to Y_s$, at a fixed locator. The Stacks project's
Lemma 29.37.15 (Tag 02GU) states only the form for one morphism $f \colon X \to S$ (étale at $x$ if
and only if flat at $x$ with fibre $X_s$ étale at $x$), which is
[étaleness at a point through flatness and the fibre](etaleness-at-a-point-through-flatness-and-the-fibre.md);
Section 29.37 (Tag 02GH) has no relative form. The page's proof sketch applies that form to $f$ and
to $f_s$ and identifies their fibres, a step no read source states.

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Morphisms of Schemes, Lemma 29.37.15 (Tag 02GU).
