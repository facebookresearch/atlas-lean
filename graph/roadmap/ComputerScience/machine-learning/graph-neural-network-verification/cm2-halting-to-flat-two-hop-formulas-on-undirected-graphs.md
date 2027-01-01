# CM2 halting reduces to universal satisfiability of flat two-hop formulas on undirected graphs

A CM2 program $P$ is a [two-register Minsky program](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) given by a list of instructions at positions $0,\ldots,|P|-1$. At position $p$, an increment adds one to the selected counter and continues at $p+1$. A conditional decrement continues at $p+1$ without changing either counter if the selected counter is zero. Otherwise it subtracts one from that counter and jumps to its target $t$. Neither instruction changes the other counter. The run halts at any position outside the list, including when it starts there.

Call a [local two-hop formula](local-two-hop-presburger-formulas.md) *flat* here if it is a Boolean combination of color tests and equalities of integer linear combinations of the following counts to $0$ or $1$:

$$
\#\{y:E(x,y)\land U_j(y)\},\qquad
\#\{(z,y):E(x,z)\land E(z,y)\land U_j(y)\}.
$$

Here $E$ is the edge relation and $U_j$ is one of the $n$ vertex colors. In particular, no count tests another count.

There is a total computable map taking $P$ and a supplied configuration $(p,a,b)\in\mathbb N^3$ to a number $n\ge 1$ and a flat formula $\varphi(x)$ over those $n$ colors. The run from position $p$ with counter values $a,b$ halts if and only if some finite nonempty $n$-graph with symmetric edge relation satisfies $\varphi$ at every vertex. Loops are allowed.

Use the standard primitive recursive product and list encodings. The program is a list of natural numbers: for $i\in\{0,1\}$, code $i$ increments counter $i$ and code $2+2t+i$ conditionally decrements it with target $t$. The output is an integer list beginning with $n$, then one formula in prefix order. Tags $0,1,2,3$ denote a color test followed by its index, negation followed by its operand, conjunction followed by its two operands, and an equality, respectively. An equality carries the right side, the number of terms and, for each term, its coefficient, hop count and color index. Color indices run from $1$ to $n$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [NGraph](ngraph.md)
- [Local modal formulas with two-hop Presburger quantifiers](local-two-hop-presburger-formulas.md)

## Proof depends on

None.

## Expansion

A good expansion states the normalization of CM2 halting to a fixed entry with zero counters and the finite symmetric model criterion for flat formulas encoding such runs.

## Sources

The reduction with these flat tests and coding conventions is derived here. The references supply the machine and formula conventions, respectively.

- A. Dudenhefner, *Certified Decision Procedures for Two-Counter Machines*, FSCD 2022, Remark 1 (zero jumps), Definition 2, Problem 5 and Theorem 6 (CM2 with a supplied configuration), pp. 16:2–4.
- M. Benedikt, C.-H. Lu, B. Motik and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://doi.org/10.4230/LIPIcs.ICALP.2024.127), ICALP 2024, LIPIcs 297, article 127, §2, Definitions 1 and 6 (graphs and integer comparisons), and §4.1, Definition 40 and the semantics on pp. 127:12–13 (formation rules and counts).
