# Reachability in live, bounded and cyclic free-choice nets

Let $(N,M_0)$ be a live, bounded and cyclic extended free-choice net whose net is connected and has at least one place and one transition. A marking $M$ is reachable from $M_0$ if and only if $M$ and $M_0$ agree on all S-invariants and $M$ marks every trap of $N$.

## Idea

Agreement on all S-invariants is necessary for reachability; the Reachability Theorem adds that the target marking marks every trap. The Second Confluence Theorem then supplies a common successor of the initial and target markings, while the Home Marking Theorem makes the target a home marking. The same home-marking characterization turns cyclicity into a condition on the traps marked by the initial marking.

## Statements

- [Reachability theorem for live, bounded and cyclic free-choice nets](reachability-theorem-for-live-bounded-cyclic-free-choice-nets.md)
- [Home markings and cyclic Petri nets](home-markings-and-cyclic-petri-nets.md)
- [First Confluence Theorem for free-choice nets](first-confluence-theorem-for-free-choice-nets.md)
- [Home Marking Theorem for live and bounded free-choice nets](home-marking-theorem-for-live-bounded-free-choice-nets.md)
- [Cyclicity of a live and bounded free-choice net is equivalent to marking every trap](cyclicity-iff-marking-every-trap.md)
- [The home-marking problem for live and bounded free-choice nets is solvable in polynomial time](polynomial-time-home-marking-for-live-bounded-free-choice-nets.md)
- [Second Confluence Theorem for free-choice nets](second-confluence-theorem-for-free-choice-nets.md)
- [Reachability in live, bounded and cyclic free-choice nets is decidable in polynomial time](polynomial-time-reachability-in-live-bounded-cyclic-free-choice-nets.md)

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf> (read 12 December 2026), Chapters 8–9.
