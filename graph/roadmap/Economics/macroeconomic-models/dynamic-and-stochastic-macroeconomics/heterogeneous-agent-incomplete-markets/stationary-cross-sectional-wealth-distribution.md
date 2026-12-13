# Stationary cross-sectional wealth distribution and aggregate asset supply

Given any optimal household savings policy $a'_{r, w}$ on $[\underline{a}, \infty) \times S$ and Markov income matrix $\Pi$, the joint asset–income dynamics define a Markov transition kernel whose invariant probability measure determines cross-sectional wealth and aggregate asset supply.

Let $(S, y, \Pi, \beta, R, w, \underline{a}, u)$ be a [Bewley–Huggett–Aiyagari household problem](bewley-huggett-aiyagari-household-problem.md) with any gross interest rate $R = 1 + r > 0$ and measurable optimal savings policy $a'_{r, w} : Z \to [\underline{a}, \infty)$ on the Borel state space $Z = [\underline{a}, \infty) \times S$.

The induced Markov transition kernel $Q_{r, w}$ on $Z$ is defined for every $(a, s) \in Z$ and Borel set $B \subseteq Z$ by

$$
Q_{r, w}\bigl((a, s), B\bigr) = \sum_{s' \in S} \mathbf{1}_B\bigl(a'_{r, w}(a, s), s'\bigr) \Pi(s, s').
$$

A Borel probability measure $\mu_{r, w}$ on $Z$ is a **stationary cross-sectional wealth–income distribution** if

$$
\mu_{r, w}(B) = \int_Z Q_{r, w}(z, B)\, d\mu_{r, w}(z)
$$

for every Borel set $B \subseteq Z$. Whenever $\mu_{r, w}$ is unique and satisfies $\int_Z |a|\, d\mu_{r, w}(a, s) < \infty$, the economy's **aggregate asset supply** at prices $(r, w)$ is

$$
EA(r, w) = \int_Z a\, d\mu_{r, w}(a, s).
$$

## Depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)

## Proof depends on

None.

## Sources

- Mark Huggett, "The risk-free rate in heterogeneous-agent incomplete-insurance economies", *Journal of Economic Dynamics and Control* 17(5–6):953–969, 1993, [doi:10.1016/0165-1889(93)90024-M](https://doi.org/10.1016/0165-1889(93)90024-M), Section 3 (Equation (5), pp. 958–959).
- S. Rao Aiyagari, "Uninsured Idiosyncratic Risk and Aggregate Saving", *The Quarterly Journal of Economics* 109(3):659–684, 1994, [doi:10.2307/2118417](https://doi.org/10.2307/2118417), Section II.B (pp. 664–666).
