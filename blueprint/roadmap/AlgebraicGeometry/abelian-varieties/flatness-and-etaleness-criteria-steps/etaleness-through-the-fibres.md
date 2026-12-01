# Étaleness through the fibres

Let $S$ be a scheme, $X$ and $Y$ schemes locally of finite presentation over $S$ and
$f \colon X \to Y$ a flat morphism over $S$. Then $f$ is étale at a point $x$ of a fibre $X_s$ if
and only if $f_s \colon X_s \to Y_s$ is étale at $x$.

**Proof sketch.** On affine opens $\operatorname{Spec} B \to \operatorname{Spec} A$ around $x$ and $y = f(x)$, with
primes $\mathfrak q$ and $\mathfrak p$, both $f$ and its base change $f_s$ are flat and of finite
presentation, so by [étaleness of a flat algebra at a prime](etaleness-of-a-flat-algebra-at-a-prime.md)
each is étale at $x$ exactly when $\kappa(x) / \kappa(y)$ is finite separable and the maximal ideal of
$\mathcal{O}_{Y,y}$, respectively of $\mathcal{O}_{Y_s,y}$, generates that of the local ring at $x$;
the two conditions agree, as the local rings of $X_s$ and $Y_s$ are those of $X$ and $Y$ modulo the
maximal ideal of $\mathcal{O}_{S,s}$.

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  étaleness
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md), for flatness

## Proof depends on

- [Étaleness of a flat algebra at a prime](etaleness-of-a-flat-algebra-at-a-prime.md)

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>: Morphisms of Schemes, Lemma 29.37.15
  (Tag 02GU).
