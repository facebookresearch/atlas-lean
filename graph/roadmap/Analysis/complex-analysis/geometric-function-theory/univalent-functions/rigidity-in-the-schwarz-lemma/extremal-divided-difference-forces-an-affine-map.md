# Extremal divided difference forces an affine map

Let $E$ be a complex normed space strictly convex over $\mathbb R$. Fix $c\in\mathbb C$ and $R_1,R_2\in\mathbb R$; $B(c,R_1)$ is the open disc about $c$ of radius $R_1$. Suppose $f:\mathbb C\to E$ is holomorphic on $B(c,R_1)$ and maps it into the closed ball of radius $R_2$ about $f(c)$. For $z_0\in B(c,R_1)$ let $v=(f(z_0)-f(c))/(z_0-c)$ if $z_0\ne c$, and $v=f\prime(c)$ otherwise, where division of a vector is scalar multiplication by the reciprocal. If $\|v\|=R_2/R_1$, then $f(z)=f(c)+(z-c)v$ throughout $B(c,R_1)$. Here $f\prime(c)$ denotes the complex derivative and $z-c$ acts on $v$ by complex scalar multiplication.

Source: Mathlib, [`Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Schwarz.lean#L291 "Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div").
