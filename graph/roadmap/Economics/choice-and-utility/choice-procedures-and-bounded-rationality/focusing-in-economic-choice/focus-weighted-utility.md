# Focus-weighted utility

Let $C \subseteq \mathbb R^K$ be a finite nonempty set of options, each a vector $c = (c_1, \dots, c_K)$ of consumption levels in $K$ attributes, and let $u_1, \dots, u_K$ be real functions (attribute utilities). The *consumption utility* of $c$ is $U(c) = \sum_{k=1}^K u_k(c_k)$. For each attribute $k$ let $\Delta_k(C) = \max_{c' \in C} u_k(c'_k) - \min_{c' \in C} u_k(c'_k)$ be the range of utilities attribute $k$ takes across the options. Given a strictly increasing function $g$ (the focus function), the *focus-weighted utility* of $c \in C$ is

$$\tilde U(c, C) = \sum_{k=1}^K g(\Delta_k(C))\, u_k(c_k),$$

and the decision maker chooses an option maximizing $\tilde U(\cdot, C)$ over $C$, while welfare is measured by $U$.

## Depends on

None.

## Proof depends on

None: a definition has no proof.

## Sources

- B. Kőszegi and A. Szeidl, "A model of focusing in economic choice", *Quarterly Journal of Economics* 128(1) (2013), 53–104, <https://doi.org/10.1093/qje/qjs049>, Section II.A, equation (1), Assumption 1 and Assumption 2 (compared against the page images of pp. 57–58).
