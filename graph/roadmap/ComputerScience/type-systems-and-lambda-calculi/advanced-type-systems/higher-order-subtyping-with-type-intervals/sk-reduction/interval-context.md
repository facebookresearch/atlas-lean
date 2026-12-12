# The interval context for the SK equations

In $F^\omega_{\cdot\cdot}$, write $*$ for the interval kind $\bot..\top$. The context $\Gamma_{\rm SK}$ starts with three type variables

$$
S:*,\qquad K:*,\qquad {\odot}:*\to *\to *.
$$

Write $A\odot B$ for the type application $(\odot\;A)\;B$, and associate $\odot$ to the left. For type variables $X,Y,Z$ of kind $*$, abbreviate the two sides of the S equation and the left side of the K equation by

$$
L_S=S\odot X\odot Y\odot Z,\qquad R_S=(X\odot Z)\odot(Y\odot Z),\qquad L_K=K\odot X\odot Y.
$$

The remaining four declarations of $\Gamma_{\rm SK}$ are type variables of dependent arrow kind. Each $X$, $Y$ or $Z$ in an interval denotes the variable bound by an arrow in the same row, not an additional entry in the context:

$$
\begin{aligned}
S_r &: (X:*)\to(Y:*)\to(Z:*)\to L_S..R_S,\\
S_e &: (X:*)\to(Y:*)\to(Z:*)\to R_S..L_S,\\
K_r &: (X:*)\to(Y:*)\to L_K..X,\\
K_e &: (X:*)\to(Y:*)\to X..L_K.
\end{aligned}
$$

## Depends on

- [Typing contexts](../syntax-and-declarative-system/ctx.md)
- [Context bindings](../syntax-and-declarative-system/binding.md)
- [Type expressions](../syntax-and-declarative-system/ty.md)
- [Kinds](../syntax-and-declarative-system/kind.md)

## Proof depends on

None.

## Sources

- Sandro Stucki and Paolo G. Giarrusso, [“A Theory of Higher-Order Subtyping with Type Intervals”](https://doi.org/10.1145/3473574), *Proc. ACM Program. Lang.* 5 (ICFP), article 69 (2021), §6, p. 69:24, declarations defining the context before Theorem 6.1.
