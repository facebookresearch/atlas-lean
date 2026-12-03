# Packing number

Let $\ell$ be a [dissimilarity](dissimilarity.md) on a set $\mathcal X$, let $A \subseteq \mathcal X$ and let
$\varepsilon$ be a real number. When there is a largest integer $m \ge 0$ for which there are points
$x_1, \dots, x_m \in \mathcal X$ whose [open balls](open-ball-of-a-dissimilarity.md) $B(x_j, \varepsilon)$ are pairwise
disjoint and contained in $A$, the *$\varepsilon$-packing number* $N(A, \ell, \varepsilon)$ is that integer, the size of
a largest packing of $A$ with disjoint open balls of radius $\varepsilon$; otherwise it is not defined.

The source takes $\varepsilon > 0$, a special case. Its Definition 4 (p. 1669) defines
$N(\mathcal X, \ell, \varepsilon)$ as the largest integer $k$ such that there exist $k$ disjoint $\ell$-open balls with
radius $\varepsilon$ "contained in $\mathcal X$", and the proof of its Theorem 6 (pp. 1682–1683) applies it to subsets
of $\mathcal X$. Here the set is any subset $A \subseteq \mathcal X$, and the balls are contained in it,
$B(x_j, \varepsilon) \subseteq A$, as in that proof.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 4.2, Definition 4 (p. 1669), and the second step of
  the proof of Theorem 6 (Appendix A.1, pp. 1682–1683).
