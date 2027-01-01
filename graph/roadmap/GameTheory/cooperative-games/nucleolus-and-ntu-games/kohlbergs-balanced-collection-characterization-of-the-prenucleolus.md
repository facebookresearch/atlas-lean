# Kohlberg's balanced-collection characterization of the prenucleolus

An efficient payoff vector $x$ is the prenucleolus of a TU game if and only if, for every real $t$, the collection of proper nonempty coalitions with excess at least $t$ at $x$ is either empty or balanced (admits positive weights summing to $1$ at every agent, together with the grand coalition).

## Proof sketch

If some nonempty level collection of proper nonempty coalitions is unbalanced, a separating direction that keeps $x(A)$ fixed raises none of its excesses and lowers at least one, and a small step keeps every lower excess below that level, contradicting minimality (the excess of the grand coalition stays $0$); conversely balancedness of all level sets forces any improving direction to raise some top excess.

## Depends on

- [Nucleolus of a TU game](nucleolus-and-prenucleolus.md)
- [Balanced cooperative game](../bondareva-shapley-theorem/is-balanced.md)

## Proof depends on

- [Schmeidler's theorem: existence and uniqueness of the nucleolus](schmeidlers-theorem-existence-and-uniqueness-of-the-nucleolus.md)

## Sources

- Elon Kohlberg, "On the Nucleolus of a Characteristic Function Game", SIAM Journal on Applied Mathematics, 1971.
