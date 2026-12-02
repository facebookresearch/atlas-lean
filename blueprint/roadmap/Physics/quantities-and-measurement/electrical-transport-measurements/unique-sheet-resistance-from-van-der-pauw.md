# Unique sheet resistance from two van der Pauw resistances

For any two positive four-probe resistances $R_A$ and $R_B$, the van der Pauw equation $e^{-\pi R_A/R_s} + e^{-\pi R_B/R_s} = 1$ has exactly one positive solution $R_s$, and it satisfies $R_s \le \pi(R_A + R_B)/(2\ln 2)$ with equality exactly when $R_A = R_B$.

Let $R_A, R_B > 0$ be the two resistances measured on a thin sample with four contacts in cyclic order, $R_A = V_{CD}/I_{AB}$ and $R_B = V_{DA}/I_{BC}$. Define for $x > 0$

$$
F(x) = e^{-\pi R_A/x} + e^{-\pi R_B/x}.
$$

**Theorem.**

1. $F$ is continuous and strictly increasing on $(0, \infty)$, with $F(x) \to 0$ as $x \to 0^+$ and $F(x) \to 2$ as $x \to \infty$; hence there is exactly one $R_s > 0$ with $F(R_s) = 1$.
2. $R_s \le \dfrac{\pi(R_A + R_B)}{2\ln 2}$, with equality if and only if $R_A = R_B$; in the symmetric case $R_s = \pi R_A/\ln 2$.
3. $R_s \ge \dfrac{\pi\min(R_A, R_B)}{\ln 2}$, again with equality if and only if $R_A = R_B$.

Units: $R_A$, $R_B$ and $R_s$ are all in ohms (the sheet resistance is $\rho/d$ for resistivity $\rho$ and thickness $d$), so each exponent is dimensionless. The equation determines $R_s$ from two measurements whatever the sample's shape; whether a sample obeys it is the content of the [van der Pauw theorem](van-der-pauw-theorem.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

Each term $e^{-\pi R/x}$ is strictly increasing in $x > 0$ for $R > 0$, tends to $0$ at $0^+$ and to $1$ at infinity, so part 1 follows from the intermediate value theorem. For part 2, convexity of the exponential gives $1 = F(R_s) \ge 2\exp\!\big(-\pi(R_A + R_B)/(2R_s)\big)$, so $\pi(R_A + R_B)/(2R_s) \ge \ln 2$, with equality in the convexity step exactly when the two exponents agree. For part 3, with $R_A \le R_B$, $F(\pi R_A/\ln 2) = \tfrac12 + 2^{-R_B/R_A} \le 1$, so monotonicity gives $R_s \ge \pi R_A/\ln 2$, with equality exactly when $R_B = R_A$.

## Sources

- K. R. Szymański, C. J. Walczyk and J. L. Cieśliński, *Determination of topological properties of thin samples by the van der Pauw method*, arXiv preprint (2019), [arXiv:1905.09775v1](https://arxiv.org/abs/1905.09775v1), Eq. (2) and the definition of sheet resistance beside it.
- University of California, Berkeley, Physics 111B Advanced Experimentation Laboratory, *Van Der Pauw Theorem* (Hall Effect in Semiconductor), [lab page](https://experimentationlab.berkeley.edu/appendices/SHE-Van-Der-Pauw-Theorem/).
