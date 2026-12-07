# Remainder Coeff

For an ordered word `u : Fin (k + 1) → Fin n`, `remainderCoeff k f x u y` is

$$
\frac{1}{k!}\int_0^1 (1-t)^k\,
  D^{k+1}f\bigl(x+t\cdot(y-x)\bigr)\bigl((e_{u(j)})_{j\in\mathrm{Fin}(k+1)}\bigr)\,dt.
$$

Here $D^{k+1}f$ denotes the `(k+1)`st iterated Fréchet derivative, and $e_i$ is the $i$th
unit coordinate vector.
