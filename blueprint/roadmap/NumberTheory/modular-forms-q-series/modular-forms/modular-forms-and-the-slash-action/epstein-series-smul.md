# Invariance of the Epstein zeta function under $\mathrm{SL}_2(\mathbb{Z})$

For $w$ in the
upper half-plane, $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ and $s \in \mathbb{C}$,
$Z(\gamma w, s) = Z(w, s)$, where
$Z(w, s) = \sum_{(m, n) \ne (0, 0)} \operatorname{Im}(w)^s |m + n w|^{-2s}$ is
`MetaMathlibExt.epsteinSeries`. The map $(m, n) \mapsto (m d + n b,\ m c + n a)$ is a bijection of
the nonzero pairs, under which the terms agree; the identity holds for the series as defined, for
every $s$. That the series converges absolutely for $\operatorname{Re}(s) > 1$ is a separate fact,
not proved here (it follows from `MetaMathlibExt.summable_norm_oggTerm` by swapping coordinates and
restricting to nonzero pairs).

## Sources

- H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture 22 (notes by B. Mirza): "$G$, as a function of $z$ satisfies $G(\frac{az + b}{cz + d}, s) = G(z, s)$ for all $\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$", for $G(z, s) = \sum' y^s / |m z + n|^{2s}$ on $\operatorname{Re}(s) > 1$.
