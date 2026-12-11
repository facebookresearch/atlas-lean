# Perimeter-to-area bound on seed loss from a habitat patch

**Setting.** A plant population is spread uniformly over an open habitat patch $H\subset\mathbb R^2$ of finite area $A>0$ and finite perimeter $L$, the one-dimensional Hausdorff measure of the boundary of $H$. Each seed is displaced from its parent at $x'$ by a random vector $X_d$ with density $f_d$, independent of $x'$, and has mean dispersal distance $\mu=\mathbb E|X_d|<\infty$. The *seed loss probability* is the chance that a random seed lands outside $H$:

$$p=\frac1A\iint_{x'\in H}\iint_{x\in H^c} f_d(x-x')\,dA\,dA .$$

**Theorem.**

$$p\le\frac{\mu L}{2A}.$$

If, in addition, the dispersal kernel is rotationally symmetric, $f_d(x)=f_d(y)$ whenever $|x|=|y|$, then

$$p\le\frac{\mu L}{\pi A}.$$

## Remarks

The source's claims beyond the statement above.

> The integral of $n(x)$ around the closed curve $\partial H$ vanishes, […]

— Hafner and Meyer, Bull. Math. Biol. 86 (2024), 141, proof of Theorem 7; arXiv:2404.09947v1, proof of Theorem 7.

> Because dividing a habitat patch into two components via a narrow roadway may increase total perimeter L without substantially altering area or seed loss, the bounds of Theorem 7 may significantly overestimate seed loss for disconnected habitats.

— Hafner and Meyer, Bull. Math. Biol. 86 (2024), 141, §6.2, pp. 17–18; arXiv:2404.09947v1, §6.2, pp. 17–18.

## Sources

- Benjamin Hafner and Katherine Meyer, "Bounding Seed Loss from Isolated Habitat Patches", *Bulletin of Mathematical Biology* 86 (2024), 141, <https://doi.org/10.1007/s11538-024-01367-0>. Preprint version: arXiv:2404.09947v1 (2024), Proposition 1 (double-integral form of $p$) and Theorem 7 (main bounds), <https://doi.org/10.48550/arXiv.2404.09947>.
