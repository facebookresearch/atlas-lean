# Scott–Suppes: semiorders have threshold representations

Scott and Suppes proved that every semiorder on a finite set arises from a numerical utility with a constant threshold: one option is preferred exactly when its utility exceeds the other's by more than one.

**Setting.** Let $X$ be a finite nonempty set and $P$ a binary relation on $X$.

**Theorem (Scott and Suppes 1958).** The relation $P$ is a semiorder if and only if there is $u \colon X \to \mathbb{R}$ with

$$
xPy \iff u(x) > u(y) + 1 \quad \text{for all } x, y \in X.
$$

**Remarks.** The threshold $1$ is a normalization; any positive constant works after rescaling $u$. Necessity is a direct check: for semitransitivity, if $u(x) > u(y) + 1 > u(z) + 2$ and $u(w) \ge u(x) - 1$ then $u(w) > u(z) + 1$. Sufficiency orders $X$ by the trace of $P$ and assigns values inductively so that the gaps encode $P$. For infinite, even countable, sets additional conditions are needed.

## Depends on

- [Semiorder](semiorder.md)

## Proof depends on

- [Semiorder](semiorder.md)

## Sources

- [Scott, D. and Suppes, P. (1958). Foundational aspects of theories of measurement. Journal of Symbolic Logic 23, 113-128.](https://doi.org/10.2307/2964389)
