# Relative valuations and indifference sets

In a [two-agent two-alternative environment](two-agent-two-alternative-environments-with-multidimensional-signals.md), agent $i$'s *relative valuation* is $\mu^i(s) = v^i_k(s) - v^i_l(s)$, and the relative valuations are *responsive* if the partial gradient $\nabla_{s^i}\mu^i(s)$ with respect to the agent's own signal is nonzero for all $s \in S$. For prices $t^i_m(s^{-i})$ as in [the ex post taxation principle](the-ex-post-taxation-principle.md) that are real-valued, the *relative transfer* is $\tau^i(s^{-i}) = t^i_k(s^{-i}) - t^i_l(s^{-i})$.

The *indifference set* of a choice function $\psi$ is

$$
I = \overline{\psi^{-1}(k)} \cap \overline{\psi^{-1}(l)} \cap \operatorname{int} S,
$$

and for $\hat s \in I$, the indifference set with fixed $\hat s^i$ is $I^i(\hat s) = \{s \in I : s^i = \hat s^i\}$. For $\hat s \in \operatorname{int} S$ write

$$
\tilde I^i(\hat s) = \{s \in \operatorname{int} S : s^i = \hat s^i,\ \mu^{-i}(s) = \mu^{-i}(\hat s)\}.
$$

## Depends on

- [Two-agent two-alternative environments with multidimensional signals](two-agent-two-alternative-environments-with-multidimensional-signals.md)
- [The ex post taxation principle](the-ex-post-taxation-principle.md)

## Proof depends on

None.

## Sources

- Philippe Jehiel, Moritz Meyer-ter-Vehn, Benny Moldovanu and William R. Zame, "The Limits of ex post Implementation", Econometrica 74(3) (2006), 585–610, doi:10.1111/j.1468-0262.2006.00675.x, Section 3, the relative valuations, Definition 3.1 (p. 590) and the definition of the sets with a tilde (p. 593).
