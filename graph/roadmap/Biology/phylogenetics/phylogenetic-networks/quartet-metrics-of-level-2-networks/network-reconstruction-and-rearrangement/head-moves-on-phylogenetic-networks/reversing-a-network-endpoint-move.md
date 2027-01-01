# Reversing a network endpoint move

If a valid head move takes a binary network $N$ to $N'$, a head move takes $N'$ back to $N$ up to label-preserving isomorphism. The same assertion holds with tail in place of head. Thus a sequence of either kind can be reversed without changing its length or the kind of any reversed step.

## Depends on

- [Relocating one end of a network arc](relocating-one-end-of-a-network-arc.md)

## Proof depends on

- Subdividing an arc and then suppressing the new vertex restores that arc.
- A label-preserving isomorphism transports the chosen arcs and the operations on them.

## Expansion

Check the convention on trivial moves. If the target was incident to the suppressed vertex, track its replacement explicitly. Otherwise use the arc created by suppression as the reverse target.

## Sources

- Remie Janssen, *Heading in the right direction? Using head moves to traverse phylogenetic network space*, DOI 10.7155/jgaa.00559, for the move setting. The inverse is obtained by tracking the affected arcs.
