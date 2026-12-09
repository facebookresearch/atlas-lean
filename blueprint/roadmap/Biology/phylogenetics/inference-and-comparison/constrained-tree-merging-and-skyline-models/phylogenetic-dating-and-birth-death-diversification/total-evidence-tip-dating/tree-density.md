# Tree Density

The density of the tree prior given the tip ages `a`: at a tree with root age $r$, it is
$h(r) / \int_{a_n}^{\infty} h \cdot \prod_{i=1}^{n-2} 1/(r - a_{i+1}) \cdot
\prod_{\ell=1}^{n-2} (s_\ell - \ell + 1)/\binom{k_\ell}{2}$ (through `ENNReal.ofReal`) on
the stated support and $0$ elsewhere, with one-based indices: $a_n$ is the last entry of `a`
(`oldestTip a`), $s_\ell$ is `availableDraws` at the $\ell$-th interior age, and $k_\ell$ is
`lineageCount`, the number of lineages present at the $\ell$-th interior age.
The formula is evaluated only on strict age order, compatible labelled mergers,
and `s_ell ≥ ell`. Subtraction in the numerator is real subtraction after casting.
Elsewhere, including age ties and tip-merger coincidences, this density version is zero.
