# Polynomial evaluation along a polynomial vector field

Let $p$ be a polynomial in finitely
many variables over a nontrivially normed field $\mathbb{K}$, and $F$ a family of polynomials
indexed by the variables. If the curve $u$ has derivative $v$ within $s$ at $t$ with velocity
$v_i = F_i(u(t))$, then $r \mapsto p(u(r))$ has derivative within the same $s$ at $t$ equal to the
value at $u(t)$ of `mkDerivation 𝕜 F p`, the polynomial
$\sum_i F_i\,\partial p/\partial X_i$. The time set $s$ is arbitrary, including singletons.
