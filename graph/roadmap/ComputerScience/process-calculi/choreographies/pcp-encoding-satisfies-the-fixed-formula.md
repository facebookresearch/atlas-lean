# The marked PCP choreography satisfies the fixed formula exactly for solvable instances

**Lemma.** Let $P=((s_i,t_i))_{i=1}^n$ be a list of $n\ge1$ pairs of finite binary words with no pair $(\epsilon,\epsilon)$, where $\epsilon$ is the empty word. Let $(\sigma_P,C_P)$ be its marked append configuration, with $str_1$ and $str_2$ the two result variables located at $A$. Then

$$
C_P\models_{\sigma_P}\Diamond\bigl((str_1@A=str_2@A)\land(str_1@A\ne\epsilon)\land(str_2@A\ne\epsilon)\bigr)
$$

if and only if there are an integer $m\ge1$ and indices $i_1,\ldots,i_m\in\{1,\ldots,n\}$, not necessarily distinct, with $s_{i_1}\cdots s_{i_m}=t_{i_1}\cdots t_{i_m}$. Here $\models_\sigma$ is satisfaction at the store $\sigma$, $\Diamond$ asserts existence of a reachable witness, and the empty-word constants are evaluated at $A$.

**Proof.** If the formula holds, the witness cannot be marked: a marked first word starts with $1$, while the second is empty or starts with $0$. The characterization of unmarked pairs gives both words as encodings of the concatenations along the same index sequence. The sequence is nonempty because the two words are nonempty. The encoding $h$ is injective, since splitting an encoded word into successive two-bit blocks recovers the original letters from the distinct blocks $00$ and $01$. Therefore equality of the encoded words implies equality of the two concatenations.

Conversely, a nonempty solution uses at least one pair, and each pair has a nonempty side. If the two concatenations are equal, they are therefore both nonempty. Their encodings are also equal and nonempty. The same characterization gives a finite execution realizing that unmarked pair, which witnesses the formula. Neither implication depends on whether the eventually modality also permits a zero-step witness: both result variables are initially empty.

## Depends on

- [The marked append choreography for binary Post correspondence](pcp-choreography-with-a-marker.md)
- [The global logic for choreographies](global-logic-for-choreographies.md)

## Proof depends on

- [Unmarked reachable word pairs are the completed PCP concatenations](reachable-word-pairs-in-the-pcp-encoding.md)
- [An injective word homomorphism preserves and reflects PCP solvability](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp-map-iff.md)

## Sources

- Marco Carbone, Davide Grohmann, Thomas T. Hildebrandt, and Hugo A. López, "A Logic for Choreographies," *Electronic Proceedings in Theoretical Computer Science* 69 (2011), pp. 29–43, <https://doi.org/10.4204/EPTCS.69.3>; [arXiv version 1](https://arxiv.org/pdf/1110.4159v1), Table 3 and Definition 4.1 (p. 37), and the displayed formula and Theorem 4.3 (p. 38). The equivalence above uses the paper's formula with the marked variant of its choreography.
