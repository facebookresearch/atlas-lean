# Quillen Gersten for essentially smooth semilocal rings

Let $R$ be a semilocal regular ring essentially smooth over a field. For every
$n\ge 0$, the augmented complex

$$
0\longrightarrow K_n(R)
\longrightarrow \bigoplus_{\operatorname{ht}\mathfrak p=0}
  K_n(\kappa(\mathfrak p))
\longrightarrow \bigoplus_{\operatorname{ht}\mathfrak p=1}
  K_{n-1}(\kappa(\mathfrak p))\longrightarrow\cdots
$$

is exact, with the Quillen localization residue maps and with negative field
$K$-groups set to zero.

## Proof sketch

The maps on $K$-groups from successive inclusions of the coherent codimension
filtration vanish by codimension effacement. The localization sequences of the
filtration then splice into the exact residue row, with its terms identified by
dévissage. At the augmentation, resolution for the regular ring $R$ identifies
$G_n(R)$ with $K_n(R)$.

## Depends on

- [The connective K-theory spectrum of a ring](../../../RingTheory/algebraic-k-theory/constructions/ring-connective-k-spectrum.md)
- [Quillen G-theory of a noetherian scheme](quillen-g-theory.md)

## Proof depends on

- [Localization for coherent G-theory](../perfect-complexes-and-descent/coherent-g-localization.md)
- [Quillen devissage for abelian categories](../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/quillen-devissage.md)
- [Waldhausen additivity before Morita normalization](../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/raw-waldhausen-additivity.md)
- [Quillen codimension inclusions vanish on K-groups](quillen-gersten-support/quillen-codimension-group-effacement.md)
- [The coniveau spectral sequence converges to G](coniveau-g-spectral-sequence.md)
- [Regular-ring K agrees with coherent G](../../../RingTheory/algebraic-k-theory/constructions/regular-ring-k-g-comparison.md)

## Sources

- C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in Mathematics 145, AMS, 2013 — [source edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), Chapter V, Theorem 9.6, Proposition 9.6.1 and the augmented complex (9.3.1).
- D. Quillen, *Higher Algebraic K-Theory: I*, in *Algebraic K-Theory I*, Lecture Notes in Mathematics 341, Springer, 1973, pp. 85–147 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Quillen-Higher-I.pdf), Proposition 5.6 and Theorem 5.11, printed pp. 132–134.
