# CGMY process

A CGMY process is a pure-jump Lévy process whose Lévy measure has the density
$k(x) = C e^{-G|x|}|x|^{-1-Y}$ for $x < 0$ and $C e^{-Mx}x^{-1-Y}$ for $x > 0$, with $C > 0$, $G, M > 0$ and $Y < 2$: a
stable-like density near zero, tempered by exponential decay in each tail. The parameter $Y$ alone decides the fine
structure: the Lévy measure is finite for $Y < 0$, and integrates $\min(1, |x|)$ for $Y < 1$ and diverges for $1 < Y < 2$, which the source reads as
finite activity and finite variation of the paths.

## Idea

Option prices need a return distribution with heavy, asymmetric tails and a flexible small-jump behaviour. CGMY takes
the Lévy density of a stable law and multiplies it by different exponential factors on the two sides, so the density decays
exponentially in each tail while its behaviour near zero is still stable-like. $C$ scales the overall activity, $G$ and $M$ set the
decay of the left and right tails, and $Y$ is the blow-up rate of the density at the origin. The case $Y = 0$ is the
variance gamma process.

## Statements

- [CGMY Lévy measure](cgmy-levy-measure.md)
- [Activity and variation of the CGMY process](cgmy-activity-and-variation.md)

## Sources

- P. Carr, H. Geman, D. B. Madan and M. Yor, "The fine structure of asset returns: an empirical investigation", *The Journal of Business* 75(2):305–332, 2002, <https://doi.org/10.1086/338705>, Section II.B (density (7)), Theorem 2 and Table 1.
