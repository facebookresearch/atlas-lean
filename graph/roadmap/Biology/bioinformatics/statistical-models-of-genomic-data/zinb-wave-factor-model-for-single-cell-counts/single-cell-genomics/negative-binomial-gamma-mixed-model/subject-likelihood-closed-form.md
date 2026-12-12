# Subject Likelihood Closed Form

Write $Y=\sum_j y_j$ and $s_j=c_jv_j$. This function returns
$\frac{b^\alpha\Gamma(Y+\alpha)}{\Gamma(\alpha)\prod_j y_j!}\,(\prod_j s_j^{y_j})(b+\sum_j s_j)^{-(Y+\alpha)}$.
For positive shape, rate and exposures, this is the subject likelihood conditional on the cell
effects.
