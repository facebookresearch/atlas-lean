# Primitive sequences and primitive cycles

A nonempty list is *primitive*, or aperiodic, when it is not the repetition of a shorter list: there is no list $\sigma$ and no $j\ge2$ with it equal to $\sigma$ repeated $j$ times. A [cycle](../ordinary-symbolic-method/cycle-construction.md), a nonempty list taken modulo rotations, is primitive when every one of its linear representations is primitive; since rotation preserves the property, one representation decides it.

Every nonempty list is the repetition of a unique primitive list, its *primitive root*, and the number of repetitions is determined with it. The same holds for cycles.

## Depends on

- [Sequence construction for unlabelled classes](../ordinary-symbolic-method/sequence-construction.md)
- [Cycle construction for unlabelled classes](../ordinary-symbolic-method/cycle-construction.md)

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, p. 729](https://ac.cs.princeton.edu/home/AC.pdf): "A sequence $\sigma \in \mathcal{S}$ is primitive (or aperiodic) if it is not the repetition of another sequence", and "A cycle is primitive if all of its linear representations are primitive."
