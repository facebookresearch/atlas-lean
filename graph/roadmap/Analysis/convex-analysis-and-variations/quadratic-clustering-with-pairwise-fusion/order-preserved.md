# Order preserved

For real observations $y_i$ on a finite set $I$, fix $\lambda\ge0$, unit precisions
$a_i=1$ and unit pair weights $w_{ij}=1$. If $x$ globally minimizes `quadraticObjective`, then
$y_i\le y_j$ implies $x_i\le x_j$ for any $i,j\in I$. In particular $y_i=y_j$ forces
$x_i=x_j$; strict order need not be preserved because distinct observations can fuse.

## Sources

- J. Chiquet, P. Gutierrez and G. Rigaill, “Fast Tree Inference With Weighted Fusion Penalties”, *Journal of Computational and Graphical Statistics* 26 (2017), 205–216, <https://doi.org/10.1080/10618600.2015.1096789>; [author version](https://arxiv.org/abs/1407.5915), Appendix A.2.1, Lemma 2 (order preservation and absence of splits).
