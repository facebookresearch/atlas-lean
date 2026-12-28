# Counting S-components through each place gives a positive S-invariant

Let $N$ be a finite ordinary, strongly connected extended free-choice net with nonempty place set $P$ and nonempty transition set $T$. Let $\mathcal C$ be a finite set of S-components whose place sets $P_X$, for $X \in \mathcal C$, cover $P$. They may overlap. Give each place $p$ the weight

$$
w(p) = |\{X \in \mathcal C : p \in P_X\}|.
$$

Then $w$ is a positive integer S-invariant: $w(p)>0$ for every $p \in P$, and for every $t \in T$ the total weight of its input places equals that of its output places.

## Depends on

- [Place/transition Petri nets](../../place-transition-petri-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [S-components of a net](../s-components.md)
- [A positive S-invariant implies boundedness](../../invariants-siphons-and-traps/positive-s-invariant-implies-boundedness.md) (the definition of a positive S-invariant for ordinary nets)

## Proof depends on

None.

## Sources

- Matěj Ošťádal, [*New look at some parts of free-choice Petri net theory*](https://www.itspy.cz/wp-content/uploads/2025/09/it_spy_2025_diplomova_prace_36.pdf), master's thesis, Palacký University Olomouc, 2025, §2.1, p. 2 (ordinary nets), convention after Lemma 6 and Definition 7, p. 7 (strong connectivity and extended free choice), Definition 10, pp. 11–12 (S-components), and §4.2, Definition 17 and the weighted proof of Corollary 2, pp. 17–18 (the weights, equation (4) and positivity).
