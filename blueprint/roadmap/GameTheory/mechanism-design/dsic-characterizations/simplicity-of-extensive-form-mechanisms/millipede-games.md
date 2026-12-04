# Millipede games

A *millipede game* is a finite perfect-information game, in the language of [rich domains, payoffs and clinching](rich-domains-payoffs-and-clinching.md), such that:

1. Nature moves at most once, at the empty history;
2. at every history where an agent moves, all actions but at most one are clinching, and after a clinching action the agent does not move again; and
3. at every history $h$, if some previously unclinchable payoff becomes impossible for the mover $i_h$ at $h$, then $C^{\subset}_{i_h}(h) \subseteq C_{i_h}(h)$.

A *millipede mechanism* is a millipede game with greedy strategies.

## Depends on

- [Rich domains, payoffs and clinching](rich-domains-payoffs-and-clinching.md)

## Proof depends on

None.

## Sources

- Marek Pycia and Peter Troyan, "A Theory of Simplicity in Games and Mechanism Design", Econometrica 91(4) (2023), 1495–1526, doi:10.3982/ECTA16310, Section 4.1 (p. 1510).
