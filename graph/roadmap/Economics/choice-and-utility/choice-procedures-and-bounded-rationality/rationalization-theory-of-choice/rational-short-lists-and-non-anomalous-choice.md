# Rational short lists and non-anomalous choice under rationalization

*Setting.* Alternatives $A$ (finite), issues, choice functions, preferences, constraint functions, models underlying a choice function, $\bar\Psi$ (the hereditary constraint functions) and anomalous choices are as on [the minimum constraint page](minimum-constraint-rationalization.md) and [the empirical content page](empirical-content-of-rationalization-theory.md). For an asymmetric relation $P_1$ on $A$, let

$$\psi_{P_1}(B) = \{x \in B : \text{no } y \in B \text{ has } y \mathrel{P_1} x\};$$

when $\psi_{P_1}(B) \ne \emptyset$ for every issue $B$, $\psi_{P_1}$ is a *rational short-list* constraint function.

**Proposition.**

1. Every rational short-list constraint function is hereditary, so it lies in $\bar\Psi$.
2. Not every hereditary constraint function is a rational short-list constraint function: on $A = \{x, y, z\}$, the function with $\psi(A) = \{x, z\}$ and $\psi(B) = B$ for every other issue is hereditary but equals no $\psi_{P_1}$.
3. If a choice function $C$ has no anomalous choices, then $\psi_C(B) = \{C(B)\}$ is hereditary, and $(P, \psi_C)$ underlies $C$ for every preference $P$. Consequently, under basic and under order rationalization theory, no alternative is revealed to be preferred to another.

## Depends on

- [Minimum constraint rationalization identifies binary-choice preferences and constraints](minimum-constraint-rationalization.md)

## Proof depends on

- [Minimum constraint rationalization identifies binary-choice preferences and constraints](minimum-constraint-rationalization.md)

Proof.

1. If no option of $B^*$ is $P_1$-above $x$, no option of $B \subseteq B^*$ is. Part 1 of the minimum constraint page gives $\psi_{P_1} \in \bar\Psi$.
2. $\psi$ is hereditary: it removes options only at $A$, and $\psi(A) \cap B \subseteq B = \psi(B)$ for every $B \subseteq A$. If $\psi = \psi_{P_1}$, then $\psi_{P_1}(\{u, v\}) = \{u, v\}$ for every pair, so no pair is related by $P_1$; then $\psi_{P_1}(A) = A \ne \{x, z\}$.
3. $\psi_C(B) \ne \emptyset$. If $B \subseteq B^*$ and $C(B^*) \in B$, then $C(B^*) = C(B)$, since otherwise $C(B)$ and $C(B^*)$ would be anomalous; so $\psi_C(B^*) \cap B \subseteq \{C(B)\} = \psi_C(B)$. A model $(P, \psi_C)$ underlies $C$ for every preference $P$, as $C(B) \in \psi_C(B)$ and $\psi_C(B)$ has no other option. For $x \ne y$, the preference $\{(y, x)\}$, and any order with $y$ above $x$, gives an underlying model without $x \mathrel{P} y$.

The source makes these points in its comparison of theories (rational short lists, and constraint functions selecting a single option consistently with WARP).

## Sources

- V. Cherepanov, T. Feddersen and A. Sandroni, "Rationalization", *Theoretical Economics* 8(3) (2013), 775–800, <https://doi.org/10.3982/TE970>, Section 6 (rational short lists, equation (2), and the single-option constraint function, pp. 785–787) and the proof of the claim in Section 6, p. 796.
