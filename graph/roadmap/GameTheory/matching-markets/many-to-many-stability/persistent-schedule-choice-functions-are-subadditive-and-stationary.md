# Persistent schedule choice functions are subadditive and stationary

For a [schedule choice function](schedule-choice-functions-and-revealed-preference.md) $C$:

1. if $C$ is persistent, it is subadditive: $C(x \vee y) \le C(x) \vee y$ for all $x, y$;
2. if $C$ is subadditive and consistent, it is stationary: $C(x \vee y) = C(C(x) \vee y)$ for all $x, y$.

So a consistent and persistent choice function is stationary.

## Depends on

- [Schedule choice functions and revealed preference](schedule-choice-functions-and-revealed-preference.md)

## Proof depends on

None beyond the statement prerequisite.

*Subadditivity.* Since $C(x \vee y) \le x \vee y$ and the componentwise order on $\mathbb{R}^n$ is a distributive lattice,

$$C(x \vee y) = C(x \vee y) \wedge (x \vee y) = \bigl(C(x \vee y) \wedge x\bigr) \vee \bigl(C(x \vee y) \wedge y\bigr).$$

As $x \le x \vee y$, persistence gives $C(x \vee y) \wedge x \le C(x)$, and $C(x \vee y) \wedge y \le y$. Hence $C(x \vee y) \le C(x) \vee y$.

*Stationarity.* Subadditivity gives $C(x \vee y) \le C(x) \vee y$, and $C(x) \le x$ gives $C(x) \vee y \le x \vee y$. The vector $C(x) \vee y$ lies in the domain, which is closed under $\vee$, so consistency applied to $C(x \vee y) \le C(x) \vee y \le x \vee y$ gives $C(C(x) \vee y) = C(x \vee y)$.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 2.1, Lemmas 1 and 2 and their proofs; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
