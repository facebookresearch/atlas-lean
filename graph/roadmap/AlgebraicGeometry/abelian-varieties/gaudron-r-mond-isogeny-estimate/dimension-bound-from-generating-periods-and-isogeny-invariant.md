# Dimension bound from generating periods and the isogeny invariant

Let $H$ be a complex [abelian variety](../abelian-schemes/abelian-scheme.md). Write $H$, up to
isogeny, as $\prod_{i=1}^t H_i^{r_i}$ with $H_i$ simple and pairwise non-isogenous, by
[Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md), and put

$$\nu(H) = \sum_{i=1}^t \frac{2 (\dim H_i)^2}{\operatorname{rk}_\mathbb{Z}
\operatorname{End}_{\bar k}(H_i)},$$

which depends only on the isogeny class of $H$. The invariant $\nu$ is subadditive and monotone:
$\max(\nu(A), \nu(B)) \le \nu(A \times B) \le \nu(A) + \nu(B)$, and $\nu(A) \le \nu(B)$ whenever $A$
is isogenous to an abelian subvariety of $B$.

Let $S \subset \Omega_H$ be finite, and suppose that $S \not\subset \Omega_{H'}$ for every strict
abelian subvariety $H'$ of $H$. Then

$$\dim H \le \operatorname{Card}(S)\thinspace \nu(H).$$

## Expansion

- Isogeny invariance of $\nu$: $\nu$ depends only on the isogeny class.
- The rank identity $\operatorname{rk}_{\operatorname{End}_{\mathbb{C}}(A)} \Omega_A = 2\dim A /
  \operatorname{rk}_{\mathbb{Z}}(\operatorname{End}_{\mathbb{C}}(A))$ for a simple complex abelian
  variety $A$.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for complex abelian varieties
- [Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md), for the decomposition of
  $H$, up to isogeny, into powers of simple abelian varieties

## Proof depends on

- [Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md), for the decomposition into
  powers of pairwise non-isogenous simple abelian varieties
- The rank identity $\operatorname{rk}_{\operatorname{End}_{\mathbb{C}}(A)} \Omega_A = 2\dim A /
  \operatorname{rk}_{\mathbb{Z}}(\operatorname{End}_{\mathbb{C}}(A))$ for a simple complex abelian variety $A$

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://doi.org/10.1215/00127094-2782528>: §8, pp. 2091–2092: the invariant $\nu$, p. 2091;
  Lemme 8.1, pp. 2091–2092.
