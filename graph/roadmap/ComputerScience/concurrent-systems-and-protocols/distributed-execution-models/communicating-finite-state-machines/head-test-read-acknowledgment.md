# Opposite-color head tests acknowledge a read with a successor

Let $A$ be a finite nonempty alphabet and let $M=A\times\{0,1\}$. In a unidirectional channel system over $M$, suppose the initial word on $\mathtt r$ has at least two letters and adjacent letters have different second components, called colors. Write $b\in\{0,1\}$ for the color of the initial head. Consider a finite run segment from this configuration in which $\mathtt r$ receives no writes and is read at most once. At any configuration of the segment, at least one of Sender's head tests on $\mathtt r$ for the languages $\{(a,1-b)\}M^*$, with $a\in A$, passes if and only if Receiver has already performed that read. Here $\{(a,1-b)\}M^*$ consists of the words beginning with the indicated letter.

## Depends on

- [Unidirectional channel systems with regular tests](unidirectional-channel-system-semantics.md)

## Proof depends on

None.

## Sources

- Petr Jančar, Prateek Karandikar and Philippe Schnoebelen, "On Reachability for Unidirectional Channel Systems Extended with Regular Tests", Logical Methods in Computer Science 11(2:2), 2015, doi:10.2168/LMCS-11(2:2)2015, arXiv:1406.5067v5; Section 3.1, p. 5, and Section 3.2, p. 6, final paragraph.
