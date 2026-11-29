# Fingerprinting codes

For a codebook $C \in \{0,1\}^{n \times d}$ with rows $c_1, \dots, c_n$ and a coalition $S \subseteq [n]$, the set of *feasible* codewords is
$F(C_S) = \{c' \in \{0,1\}^d : \forall j \in [d]\ \exists i \in S,\ c'_j = c_{ij}\}$.

For $n, d \in \mathbb{N}$ (either may be $0$), an *$(n, d)$-fingerprinting code* is a pair of randomized algorithms $(\mathrm{Gen}, \mathrm{Trace})$, given by their output distributions: $\mathrm{Gen}$ draws a codebook $C \in \{0,1\}^{n \times d}$ together with a key $k$ from a probability mass function on such pairs, the key being all that it shares with $\mathrm{Trace}$ (it may contain $C$), and $\mathrm{Trace}(k, c')$, for the key and a word $c' \in \{0,1\}^d$, is a probability distribution on $[n] \cup \{\bot\}$: an accused user, or $\bot$, no accusation. For a real number $\xi$, the code has *security $\xi$* if $0 < \xi \le 1$ and, for every coalition $S \subseteq [n]$, the empty one included, and every possibly randomized adversary $A$ that sees only $C_S$ and need not output a feasible word, with $c' \leftarrow A(C_S)$:

1. $\Pr[c' \in F(C_S) \wedge \mathrm{Trace}(k, c') = \bot] \le \xi$;
2. $\Pr[\mathrm{Trace}(k, c') \in [n] \setminus S] \le \xi$;

the probabilities taken over the coins of $\mathrm{Gen}$, $A$ and $\mathrm{Trace}$.

## Remarks

- A word is feasible exactly when it has the bit $b$ in every column where all members of $S$ have the bit $b$ ([Feasible words are those that satisfy the marking condition](feasible-iff-marking-feasible.md)); so, for a nonempty coalition, a feasible word is constrained only on the columns where all members of $S$ agree.
- Tardos's construction gives such codes with a nearly optimal number of users for their length: [Tardos's fingerprinting codes](../differential-privacy-lower-bounds/tardos-s-fingerprinting-codes.md).
- Bun, Ullman and Vadhan use such codes to lower-bound the sample complexity of approximate differential privacy: [Fingerprinting codes give sample-complexity lower bounds for approximate differential privacy](../differential-privacy-lower-bounds/fingerprinting-codes-give-sample-complexity-lowe.md).

## Sources

- M. Bun, J. Ullman and S. Vadhan, "Fingerprinting codes and the price of approximate differential privacy", *SIAM Journal on Computing* 47(5):1888–1938, 2018, <https://arxiv.org/abs/1311.3158>: Section 3 (feasible codewords, Definition 3.1 and Theorem 3.2).
