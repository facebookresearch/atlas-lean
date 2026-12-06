# The canonical shifted-adjunction comparison map

Let $C,D$ be closed symmetric monoidal categories and $L\dashv F\dashv R$
with $F:D\to C$ strong symmetric monoidal and preserving internal Homs. Fix
$d\in C$ and $b:R1_C\cong Ld$, and use the canonical induction projection
isomorphism $\bar\pi_{Y,X}:L(FY\otimes X)\cong Y\otimes LX$. Write
$L^\# X=L(X\otimes d)$ and let $\eta$ and $\varepsilon$ be the unit and counit
of $F\dashv R$. Define the maps

$$
\tau_0:1_D\xrightarrow{\eta_{1_D}}RF1_D\cong R1_C\xrightarrow{b}Ld,
\qquad
\tau_Y:Y\cong Y\otimes1_D\xrightarrow{1\otimes\tau_0}Y\otimes Ld
\xrightarrow{\bar\pi_{Y,d}^{-1}}L^\# FY.
$$

The comparison is $\omega_X=L^\#(\varepsilon_X)\circ\tau_{RX}:RX\to L^\# X$.

## Construction

Naturality of $\bar\pi$ and of the adjunction transformations makes $\tau$
and $\omega$ natural. The triangle identity for $F\dashv R$ gives
$\omega_{FY}\circ\eta_Y=\tau_Y$.

## Depends on

- [The closed-monoidal Wirthmüller comparison data](wirthmuller-context-data.md)

## Sources

- H. Fausk, P. Hu and J. P. May, *Isomorphisms between left and right adjoints*,
  Theory and Applications of Categories 11 (2003), 107–131, [published edition](https://tac.mta.ca/tac/volumes/11/4/11-04.pdf),
  §6, (6.1), (6.4)–(6.7), pp. 120–122.
