# Majorization of non-decreasing functions on the unit interval

Work in $L^1 = L^1([0, 1])$, the space of classes of functions integrable on $[0, 1]$ for Lebesgue measure, identifying functions equal almost everywhere; the integrals of a class are those of any of its representatives. A class is *non-decreasing* if it has a representative that is non-decreasing on $[0, 1]$. For classes $f, g \in L^1$, $f$ *majorizes* $g$, written $g \prec f$, if $f$ and $g$ are both non-decreasing and

$$
\int_x^1 g(s)\, ds \le \int_x^1 f(s)\, ds \quad \text{for all } x \in [0, 1], \qquad \int_0^1 g(s)\, ds = \int_0^1 f(s)\, ds.
$$

In particular, no class majorizes, or is majorized by, a class that is not non-decreasing.

## Remarks

Other pages state the related definitions: [weak majorization](weakly-majorizes.md), and, for a non-decreasing right-continuous $f : [0, 1] \to \mathbb{R}$, the sets of [mean-preserving spreads](mean-preserving-spreads.md) $\mathrm{MPS}(f)$, of [weak mean-preserving spreads](weak-mean-preserving-spreads.md) $\mathrm{MPS}_w(f)$ and of [mean-preserving contractions](mean-preserving-contractions.md) $\mathrm{MPC}(f)$.

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 1.1, condition (1), p. 1559, for the majorization of non-decreasing right-continuous integrable functions from $[0, 1]$ to $\mathbb{R}$; identifying functions equal almost everywhere is this definition's convention.
