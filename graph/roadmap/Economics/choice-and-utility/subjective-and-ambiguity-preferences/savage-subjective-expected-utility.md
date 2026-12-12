# Savage's subjective expected utility theorem

Seven axioms on preferences over Savage acts are equivalent to ranking acts by expected utility with respect to a unique subjective probability.

**Setting.** Let $S$, $X$, $\mathcal{F} = X^S$, the acts $f_A g$, the conditional relations $\succsim_A$, null events, convex-ranged finitely additive probabilities and the integral $\int \cdot\,d\mu$ be as in the Savage model. For $s \in S$ and an act $g$, $g(s)$ also denotes the constant act with value $g(s)$. The postulates on a relation $\succsim$ on $\mathcal{F}$ are:

- **P1** $\succsim$ is complete and transitive.
- **P2** For all acts $f, g, h, h'$ and every event $A$: $f_A h \succsim g_A h \iff f_A h' \succsim g_A h'$.
- **P3** For every non-null event $A$ and all $x, y \in X$: $x \succsim_A y \iff x \succsim y$.
- **P4** For all events $A, B$ and all $x, y, x', y' \in X$ with $x \succ y$ and $x' \succ y'$: $x_A y \succsim x_B y \iff x'_A y' \succsim x'_B y'$.
- **P5** There are $x, y \in X$ with $x \succ y$.
- **P6** For all acts $f, g$ with $f \succ g$ and every $x \in X$ there is a finite partition $A_1, \dots, A_n$ of $S$ such that $x_{A_i} f \succ g$ and $f \succ x_{A_i} g$ for every $i$.
- **P7** For every event $A$ and all acts $f, g$: if $f \succsim_A g(s)$ for every $s \in A$, then $f \succsim_A g$; and if $g(s) \succsim_A f$ for every $s \in A$, then $g \succsim_A f$.

**Theorem (Savage 1954).** A relation $\succsim$ on $\mathcal{F}$ satisfies P1–P7 if and only if there exist a convex-ranged finitely additive probability $\mu$ on $S$ and a bounded nonconstant function $u\colon X \to \mathbb{R}$ such that $(u, \mu)$ is a subjective expected utility representation of $\succsim$:

$$f \succsim g \iff \int u \circ f\,d\mu \ge \int u \circ g\,d\mu \quad \text{for all } f, g \in \mathcal{F}.$$

In that case $\mu$ is unique, $u$ is unique up to a positive affine transformation $a u + b$ with $a > 0$, and an event $A$ is null if and only if $\mu(A) = 0$.

## Depends on

- [Savage acts and the subjective expected utility model](savage-acts-and-subjective-expected-utility.md)
- [Rational preference relation](../preference-relations-and-choice/preference.md)

## Proof depends on

- [Savage acts and the subjective expected utility model](savage-acts-and-subjective-expected-utility.md)
- [Expected-utility theorem with closed mixture contours for a bundled preference](../von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)

## Expansion

- Subjective probability: P1–P5 make "$A$ is at least as likely as $B$" (defined by $x_A y \succsim x_B y$ for $x \succ y$) a qualitative probability, and P6 makes it fine and tight, which yields a unique convex-ranged finitely additive $\mu$ representing it.
- Simple acts: use $\mu$ to identify each finite-range act with a lottery on $X$, check that the induced order on lotteries satisfies the von Neumann–Morgenstern axioms, and obtain $u$.
- All acts: use P7 to extend the representation from finite-range acts to arbitrary acts and to prove that $u$ is bounded.

## Sources

- Leonard J. Savage, *The Foundations of Statistics*, Wiley, 1954 (2nd rev. ed., Dover, 1972).
- Peter C. Fishburn, "Subjective expected utility: A review of normative theories", *Theory and Decision* 13:139–199, 1981, [doi:10.1007/bf00134215](https://doi.org/10.1007/bf00134215).
