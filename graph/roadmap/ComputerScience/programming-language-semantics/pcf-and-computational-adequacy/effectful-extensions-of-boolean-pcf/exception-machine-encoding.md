# Encoding two counters by exception payloads

Let $P$ be a deterministic two-register Minsky program with labels $0,\ldots,m$, where $m\geq 0$. Use the explicit halt convention: each label has exactly one instruction, either an increment with a jump, a zero test with decrement on the positive branch, or a halt with no outgoing step. All jump targets belong to the label set. The registers are numbered $0,1$.

**Machine input convention for this page.** Encode the table as a binary numeral beginning with $1$, then $m$, then the instructions in label order. Write each number $r$ after that first bit as $1^r0$. The instruction records are $(0)$ for halt, $(1,j,k)$ for increment and $(2,j,k,\ell)$ for test, with the fields in the order used below.

Put $A=\mathbf{unit}\to\mathbf{unit}$. Represent a register holding $n\in\mathbb N$ by a value $v_n:A$:

$$
v_0=\lambda x.x,\qquad v_{n+1}=\lambda x.\mathbf{raise}\ \mathsf{E}_A(v_n).
$$

Define $T(P)$ by mutual recursion, with one function $f_i$ of two arguments $c_0,c_1:A$ for each label $i$. Use $\mathbf{unit}$ as the common result type here. The initial expression is $f_0\,v_0\,v_0$. Write $F_k$ for $f_k\,c_0\,c_1$ in the scope where it occurs. The body of $f_i$ is determined by instruction $i$:

- Halt: $\mathbf{fail}$.
- Increment register $j$ and jump to $k$: $\mathbf{let}\ c_j=\lambda x.\mathbf{raise}\ \mathsf{E}_A(c_j)\ \mathbf{in}\ F_k$. The occurrence on the right of the binding denotes the old argument.
- Test register $j$, jumping to $k$ at zero or decrementing and jumping to $\ell$ otherwise:

    $$
    \mathbf{try}\ (c_j\,();F_k)\ \mathbf{with}\ \mathsf{E}_A(c_j)\Rightarrow F_\ell.
    $$

    Only $F_\ell$ uses the binding supplied by the handler.

Here $j\in\{0,1\}$. A let binding is application of an abstraction, and sequencing is let with a fresh unused variable. Mutual recursion abbreviates the derived form of §2.1: bind each $f_i$ in label order by a let to its fixed point, with the definitions of all other functions recursively inserted around its body. Each insertion omits the function being defined from that group; the empty group leaves the body unchanged. Multiple parameters stand for successive abstractions.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Expressions of Boolean PCF with exceptions](exception-expressions.md)
- [Typing of Boolean PCF with exceptions](exception-typing.md)
- [Types of Boolean PCF](ty.md)
- [Unit](unit.md)
- [Expressions of Boolean PCF](expr.md)
- [Typing of Boolean PCF](has-type.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.1, p. 3 (let, sequencing and mutual recursion), §2.2, Definitions 2.2–2.3, p. 4 (machines), and §3.1, p. 5, proof of Theorem 3.1 (numerals and instruction translation); the common result type is fixed here. The [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 18 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2. The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9(POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
