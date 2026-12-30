# Averaged operators

Let $H$ be a real inner product space, let $D \subseteq H$, possibly empty, and let $\alpha$ be a real number. An operator $T \colon D \to H$ is *$\alpha$-averaged* if $\alpha \in (0, 1]$ and there is an operator $N \colon D \to H$ that is nonexpansive, that is, $\|Nx - Ny\| \le \|x - y\|$ for all $x, y \in D$, such that $T = (1 - \alpha) I + \alpha N$:

$$
Tx = (1 - \alpha)\, x + \alpha\, Nx \qquad \text{for every } x \in D.
$$

The value $\alpha = 1$ is allowed, and no operator is $\alpha$-averaged when $\alpha \notin (0, 1]$. The operator $N$ need not map $D$ into itself.

## Sources

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Definition 4.33, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
- P. L. Combettes and I. Yamada, "Compositions and convex combinations of averaged nonexpansive operators", [arXiv:1407.5100v2](https://arxiv.org/abs/1407.5100v2), 2014, Definition 1.1, p. 2, for $D$ nonempty and $\alpha \in (0, 1)$.
