# The minion of compatible BLP and AIP pairs

The $n$-ary elements of $\mathscr M_{\mathrm{BLP+AIP}}$ are the pairs $(b,z)$ of an $n$-ary element of $\mathscr M_{\mathrm{BLP}}$ and an $n$-ary element of $\mathscr M_{\mathrm{AIP}}$ satisfying

$$
b_i=0\ \Longrightarrow\ z_i=0\qquad(1\le i\le n).
$$

In other words, $\operatorname{supp}(z)\subseteq\operatorname{supp}(b)$; equality is not required. Minors act componentwise: $(b,z)^\pi=(b^\pi,z^\pi)$. To see why this stays in the minion, suppose a coordinate of $b^\pi$ vanishes. Nonnegativity forces every $b_i$ in that fiber to vanish, so all the corresponding $z_i$ vanish and their sum is zero as well.

## Depends on

- [The basic linear programming minion](basic-linear-minion.md)
- [The affine integer minion](affine-integer-minion.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §2, “Minions,” before Theorem 2.1.
