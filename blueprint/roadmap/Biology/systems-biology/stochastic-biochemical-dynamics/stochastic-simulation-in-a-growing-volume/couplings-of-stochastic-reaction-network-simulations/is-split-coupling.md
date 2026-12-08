# Is Split Coupling

A split coupling of two reaction networks with reaction vectors $\zeta_k$ and intensities
$\lambda_k$ and $\lambda'_k$: the processes $X$ and $Z$ start at a common random initial state
$x_0$ in $\mathbb Z^d$, independent of three families $Y_{0k}$, $Y_{1k}$ and $Y_{2k}$ of
independent unit-rate Poisson processes with càdlàg paths, and almost surely, for every $t \ge 0$,

$$
X(t) = x_0 + \sum_k \Big[Y_{0k}\Big(\int_0^t r_{0k}(X(v), Z(v))\,dv\Big)
  + Y_{1k}\Big(\int_0^t r_{1k}(X(v), Z(v))\,dv\Big)\Big] \zeta_k,
$$

$$
Z(t) = x_0 + \sum_k \Big[Y_{0k}\Big(\int_0^t r_{0k}(X(v), Z(v))\,dv\Big)
  + Y_{2k}\Big(\int_0^t r_{2k}(X(v), Z(v))\,dv\Big)\Big] \zeta_k,
$$

where the $r_{ik}$ are the split rates. The shared family $Y_{0k}$ drives the common
reactions, and $Y_{1k}$ and $Y_{2k}$ drive the residual reactions of $X$ and $Z$. The
integrated intensities of $X$ and $Z$ are almost surely finite on every bounded interval, and
$x_0$, $X$ and $Z$ are measurable.
