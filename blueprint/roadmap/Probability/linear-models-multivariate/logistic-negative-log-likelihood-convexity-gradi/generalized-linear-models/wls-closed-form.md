# Closed-form weighted least-squares candidate

For a design $X$, weights $w$ and responses
$z$, the closed-form weighted least-squares candidate is the generalized least-squares formula with
covariance $\operatorname{diag}(w)^{-1}$ applied to $z$. The companion result `wlsClosedForm_eq`
gives its form for nonzero weights.
