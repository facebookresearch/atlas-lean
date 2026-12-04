# Quillen Gersten for essentially smooth semilocal rings

Let R be a semilocal regular ring essentially smooth over a field. For every $n\ge0$,
the augmented complex $0\to K_n(R)\to\bigoplus_{\mathrm{ht}\mathfrak
p=0}K_n(\kappa(\mathfrak p))\to\bigoplus_{\mathrm{ht}\mathfrak
p=1}K_{n-1}(\kappa(\mathfrak p))\to\cdots$ is exact, using Quillen localization residue
maps and zero negative field groups.

## Proof sketch

Quillen's moving/local presentation argument gives group-level codimension effacement:
each inclusion in the coherent-module filtration induces the zero map on $K_q$ for
$q\ge0$. Localization and devissage then splice the exact residue row, and regular
resolution identifies coherent $G_q$ with $K_q$.

## Depends on

- [The connective K-theory spectrum of a ring](../../../RingTheory/algebraic-k-theory/constructions/ring-connective-k-spectrum.md)
- [Quillen G-theory of a noetherian scheme](quillen-g-theory.md)

## Proof depends on

- [Localization for coherent G-theory](../perfect-complexes-and-descent/coherent-g-localization.md)
- [Quillen devissage for abelian categories](../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/quillen-devissage.md)
- [Waldhausen additivity before Morita normalization](../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/raw-waldhausen-additivity.md)

## Sources

- C. A. Weibel, The K-book: An introduction to algebraic K-theory, Graduate Studies in Mathematics 145, AMS, 2013 — [checked edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), V Theorem 9.6, Proposition 9.6.1 and the augmented complex (9.3.1).
