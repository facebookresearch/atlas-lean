# θ-update of the alternating algorithm

For a design matrix $X$, centered log counts
$y$ (taxon $j$'s column is $y_j$) and coefficient vectors $\beta_j$, the update of the
sample-specific bias is the mean over the $d$ taxa

$$\theta\leftarrow\frac1d\sum_{j=1}^d\bigl(y_j-X\beta_j\bigr)$$

(an empty mean is $0$).

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1.
