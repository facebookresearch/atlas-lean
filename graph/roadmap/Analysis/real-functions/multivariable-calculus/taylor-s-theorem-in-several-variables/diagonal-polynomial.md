# Diagonal Polynomial

For a continuous real `m`-linear form `L` on $\mathbb{R}^n$, `diagonalPolynomial L` is

$$
\sum_{u : \mathrm{Fin}(m)\to\mathrm{Fin}(n)}
  C\bigl(L((e_{u(j)})_{j\in\mathrm{Fin}(m)})\bigr)\prod_{j\in\mathrm{Fin}(m)} X_{u(j)}.
$$

The sum runs over all ordered words `u` of length `m` in the coordinate indices. Here $e_i$
is the $i$th unit coordinate vector, `C` embeds real constants, and $X_i$ is the $i$th variable.
