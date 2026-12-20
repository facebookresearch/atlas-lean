# Semi-S-components are S-components in live bounded nets

Let $N$ be a finite ordinary, strongly connected extended free-choice net with at least one place and one transition. Suppose there is a marking $M_0$ such that $(N,M_0)$ is live and bounded. Then every semi-S-component of $N$ is an S-component of $N$.

## Remarks

The source's claims beyond the statement above.

Ošťádal (§4.3, pp. 22–23, immediately before §4.4) also states this in terms of minimal siphons: under these hypotheses each minimal siphon generates an S-component. See [the characterization of minimal siphons](semi-s-component-siphon.md#remarks).

## Depends on

- [Place/transition Petri nets](../../place-transition-petri-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)
- [Semi-S-components](semi-s-components.md)
- [S-components of a net](../s-components.md)

## Proof depends on

- [The places of a semi-S-component form a siphon](semi-s-component-siphon.md)
- [Live free-choice nets have the siphon–trap property](../live-free-choice-nets-have-the-siphon-trap-property.md)
- [Well-formed nets have a positive T-invariant](../../invariants-siphons-and-traps/well-formed-nets-have-a-positive-t-invariant.md)
- [T-invariants and reproducing firing sequences](../../invariants-siphons-and-traps/t-invariants-and-reproducing-sequences.md) (balance at each place)

## Sources

- Matěj Ošťádal, [*New look at some parts of free-choice Petri net theory*](https://www.itspy.cz/wp-content/uploads/2025/09/it_spy_2025_diplomova_prace_36.pdf), master's thesis, Palacký University Olomouc, 2025, Definition 4, p. 6, convention after Lemma 6 and Definition 7, p. 7, §4.1, Definitions 10 and 14 and the convention before Observation 7, pp. 11–15, and §4.3, Theorem 21, (a) implies (b), pp. 21–22 (proved there using semi-T-components), and the paragraph ending on p. 23 (minimal siphons).
