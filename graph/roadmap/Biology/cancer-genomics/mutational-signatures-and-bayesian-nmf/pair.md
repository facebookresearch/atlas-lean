# Pair

Factor data for third-order arrays `A` and `B`: matrix GSVDs `row` of
`(rowMode A, rowMode B)`, `x` of `(xMode A, xMode B)` and `y` of `(yMode A, yMode B)`, whose
columns are indexed by `X × Y`, `X` and `Y`, respectively. The row frames $U_i$ come from `row`;
the common right bases $V_x,V_y$ come from `x` and `y`. Thus
$\mathrm{rowMode}(A)=U_1\operatorname{diag}(\sigma_1)V^T$ and
$\mathrm{rowMode}(B)=U_2\operatorname{diag}(\sigma_2)V^T$ with the data of `row`, and likewise for
`x` and `y` with right factors $V_x$ and $V_y$. No core or reconstruction hypothesis is
supplied.
