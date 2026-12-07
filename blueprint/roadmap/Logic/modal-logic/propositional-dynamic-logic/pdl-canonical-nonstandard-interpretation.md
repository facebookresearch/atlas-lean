# The canonical nonstandard PDL interpretation

Call a set of PDL formulas consistent if no negation of a finite conjunction from the set
is a Segerberg theorem, where the empty conjunction is $\top$. The worlds of the canonical
interpretation $N$ are the inclusion-maximal consistent sets. For every formula $\psi$ and
every program $\alpha$, put

$$
\begin{aligned}
\llbracket \psi \rrbracket_N &= \{u : \psi \in u\},\\
u R_\alpha^N v &\quad\Longleftrightarrow\quad \text{for every formula }\chi,\ [\alpha]\chi \in u \ \,\Rightarrow\, \chi \in v.
\end{aligned}
$$

These assignments make $N$ a nonstandard PDL interpretation. In particular the construction
interprets programs that are tests by the identity on worlds containing the guard; its
iteration relation is not required to be the standard reflexive-transitive closure.

## Depends on

- [Segerberg derivability for PDL](segerberg-derivability.md)
- [Nonstandard interpretations for the PDL completeness proof](pdl-nonstandard-interpretation.md)

## Proof depends on

- [Zorn's lemma](../../../Order/ordered-sets/zorns-lemma.md) (every chain of consistent sets has consistent union).

## Sources

- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §7.1, Lemmas 7.1–7.4 and Theorem 7.5, pp. 204–208 (including Lemma 7.4(iii), the test case).
