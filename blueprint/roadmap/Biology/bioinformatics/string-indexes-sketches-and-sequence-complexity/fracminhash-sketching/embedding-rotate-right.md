# Rotating a word turns its Mykkeltveit embedding

Let $k \ne 0$ and let `x` be a word of
length $k$ over `Fin σ`. The embedding of $x' =$ `rotateRight x` is that of `x` turned
counterclockwise by the angle $2\pi / k$: $R(x') = \cos(2\pi/k) R(x) - \sin(2\pi/k) I(x)$ and
$I(x') = \sin(2\pi/k) R(x) + \cos(2\pi/k) I(x)$.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Minimum decycling sets (the embedding as a weighted sum of the $k$th roots of unity), and Figure 1.
