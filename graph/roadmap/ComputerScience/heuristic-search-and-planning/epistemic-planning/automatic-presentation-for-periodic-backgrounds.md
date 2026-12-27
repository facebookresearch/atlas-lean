# Effective automatic presentations for periodic backgrounds

Let $\alpha,\beta,\gamma$ be finite binary words with $|\alpha|,|\gamma|\ge 1$. Define $c=\alpha^\omega\beta\gamma^\omega$ by placing $\beta$ at the origin, with copies of $\alpha$ to its left and copies of $\gamma$ to its right, all read in increasing order of position. The last copy of $\alpha$ ends at $-1$ and the first copy of $\gamma$ starts at $|\beta|$, even when $\beta$ is empty.

**Proposition.** The infinite linear state $S_c$ is automatic. A single algorithm takes $\alpha,\beta,\gamma$ and outputs an automatic presentation of $S_c$, including a name for position $0$.

For this page's coding convention, read the initial $1$ followed by $1^{|u|}0u$ for each of $\alpha,\beta,\gamma$ in order as a binary natural number, most significant bit first. The output uses the code for pointed S5 presentations. The algorithm is a computable function on natural numbers, with its output prescribed only on valid inputs.

## Depends on

- [Infinite linear S5 states for binary configurations](infinite-linear-s5-states.md)
- [Automatic presentations of pointed S5 states](automatic-presentations-of-pointed-s5-states.md)
- [Turing computable equals recursive](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

None.

## Sources

- Sébastien Lê Cong, Sophie Pinchinat and François Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §4.2, the anchoring example and Proposition 1 (p. 4784).
