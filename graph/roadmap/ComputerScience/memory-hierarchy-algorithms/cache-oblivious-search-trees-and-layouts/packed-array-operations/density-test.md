# Density test for a packed memory array window

Fix real parameters $0<\rho_L<\rho_R<\tau_R<1$. Let $s,h,d,c$ be natural numbers: the segment length, tree height, depth and element count. The count is *within the thresholds* at this depth if and only if

$$
\rho(d)\le \frac{c}{s\,2^{\max(h-d,0)}}\le\tau(d).
$$

The denominator is the capacity from [Windows in a packed memory array](windows.md). The bounds are those of [Lower density threshold in a packed memory array](lower-threshold.md) and [Upper density threshold in a packed memory array](upper-threshold.md), respectively. Division is real with $x/0=0$, so the middle term is zero when $s=0$. The test does not require that $d\le h$ or that $c$ fit in the window.

## Sources

- Michael A. Bender, Erik D. Demaine and Martín Farach-Colton, [*Cache-Oblivious B-Trees*](https://erikdemaine.org/papers/CacheObliviousBTrees_SICOMP/paper.pdf), SIAM Journal on Computing 35(2) (2005), §2.3, pp. 8–9 of the authors' copy, for density and the inclusive bounds at a node. The extension to arbitrary natural arguments is a convention here.
