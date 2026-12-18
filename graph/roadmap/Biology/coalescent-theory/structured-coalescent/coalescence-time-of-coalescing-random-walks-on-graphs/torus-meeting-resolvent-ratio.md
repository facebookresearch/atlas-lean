# Resolvent ratio for the meeting time of two torus walks

Use the torus $V_L$, migration parameter $\nu$, and projected displacement law $q_L$ of the stepping-stone model, but run two independent discrete-time walks $W^1$ and $W^2$ from deterministic sites with difference $x\in V_L$. Each walk stays put with probability $1-\nu$ and otherwise adds an independent displacement with law $q_L$. For $n\ge 0$ put $X_n=W^2_n-W^1_n$, and for $s\ge 0$ put $Y_s=X_{\lfloor s/\nu\rfloor}$. Let $\mathbb P_x$ and $\mathbb E_x$ denote probability and expectation for this starting difference, and let $\widehat T_0=\inf\{s\ge 0:Y_s=0\}$, with $\inf\varnothing=\infty$. For every $\lambda>0$, define $G_L(x,\lambda)=\int_0^\infty e^{-\lambda s}\mathbb P_x(Y_s=0)\,ds$. Then

$$
\mathbb E_x[e^{-\lambda\widehat T_0}]=\frac{G_L(x,\lambda)}{G_L(0,\lambda)},
$$

where the exponential is taken to be zero when $\widehat T_0=\infty$.

## Depends on

- [Neutral Moran stepping-stone model on a two-dimensional torus](torus-moran-stepping-stone.md)

## Proof depends on

None.

## Sources

- J. T. Cox and R. Durrett, The stepping stone model: New formulas expose old myths, Annals of Applied Probability 12 (2002), 1348–1377, doi:10.1214/aoap/1037125866, Section 3, equation (3.1), p. 1358.
