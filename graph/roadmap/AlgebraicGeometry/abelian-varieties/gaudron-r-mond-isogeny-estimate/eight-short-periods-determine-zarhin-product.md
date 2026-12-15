# Eight short periods determine the Zarhin product of a simple abelian variety

Let $A$ be a $k$-simple [abelian variety](../abelian-schemes/abelian-scheme.md) of dimension $g$
over a number field $k$, all of whose endomorphisms are defined over $k$. Let $Z(A) = (A \times
\widehat A)^4$, with $\widehat A$ the [dual abelian variety](../dual-abelian-variety.md), which has
a principal polarization over $k$ by [Zarhin's trick](../zarhin-trick.md). Fix a complex embedding
$\sigma_0 \colon k \hookrightarrow \mathbb{C}$. For every free family $(\omega_1, \dots,
\omega_{16g})$ of $\Omega_{Z(A)_{\sigma_0}}$, there is a subset $S \subset \lbrace \omega_1, \dots,
\omega_{16g}\rbrace $ of cardinality $8$ such that the only abelian subvariety of
$Z(A)_{\sigma_0}$ whose tangent space contains $S$ is $Z(A)_{\sigma_0}$ itself.

## Expansion

- $k$-simplicity with all endomorphisms defined over $k$ implies $A_{\sigma_0}$ is simple over
  $\mathbb{C}$, so abelian subvarieties of $A_{\sigma_0}^8$ have dimensions in $\lbrace 0, g, \dots,
  8g\rbrace $.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Dual abelian variety](../dual-abelian-variety.md), for $\widehat A$
- [Zarhin's trick](../zarhin-trick.md), for the principal polarization of $Z(A)$

## Proof depends on

- [Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md), for the decomposition of
  abelian subvarieties of $Z(A)_{\sigma_0}$
- The dimension-divisibility property of abelian subvarieties of $A_{\sigma_0}^8$: each has dimension
  in $\lbrace 0, g, \dots, 8g\rbrace $

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://doi.org/10.1215/00127094-2782528>: Lemme 8.3, pp. 2093–2094.
