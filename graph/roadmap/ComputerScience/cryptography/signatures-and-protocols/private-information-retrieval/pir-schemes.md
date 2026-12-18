# Private information retrieval schemes

A one-round private information retrieval scheme uses a nonnegative integer $n$, an entry
alphabet $\beta$, and a set $S$ of servers that each hold the same database
$x \colon [n] \to \beta$, where $[n]=\{0,\ldots,n-1\}$ is empty when $n=0$.
For a bit database, take $\beta=\{0,1\}$. Let $R$ be the set of coin values and $C$ be the
set of retained client states. For each server $s \in S$, let $Q_s$ and $A_s$ be its query
and answer alphabets, respectively. A scheme consists of:

- **Query generation:** Given an index $i \in [n]$ and a coin value $r \in R$, produce a query
  tuple $(q_s)_{s \in S} \in \prod_{s \in S} Q_s$ and a retained state $c \in C$. This function
  receives no database or replies.
- **Answers:** Server $s$ deterministically produces an answer in $A_s$ from the replicated
  database $x$ and its query $q_s$.
- **Reconstruction:** Given $c$ and the tuple of answers in $\prod_{s \in S} A_s$, the client
  produces an entry in $\beta$.

Common query and answer alphabets are constant families. No finiteness or nonemptiness is
required of $S$, $\beta$, $R$, $C$, $Q_s$, or $A_s$. The scheme data do not include a probability
law for the coin values or assert correctness or privacy.

## Related topics

- [Perfect correctness](perfectly-correct-iff.md)
- [Perfect coalition privacy](t-private-iff.md), [ordinary privacy](t-private-one-iff.md), and
  [statistical privacy](statistically-private-iff.md)
- [Common-alphabet communication](communication-bits-const.md) and
  [per-server communication](communication-bits-eq-sum.md)
- [The indexed model, tuple privacy, and the uniform-to-indexed embedding](private-information-retrieval.md)

## Sources

- B. Chor, O. Goldreich, E. Kushilevitz and M. Sudan,
  [Private Information Retrieval](https://doi.org/10.1145/293347.293350),
  *Journal of the ACM* 45(6), 1998, pp. 965–981, §2.1, Definition 1 (the one-round model).
