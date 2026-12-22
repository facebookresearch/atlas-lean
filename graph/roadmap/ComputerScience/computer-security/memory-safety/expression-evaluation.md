# Expression evaluation in the memory-safe language

An expression $e$ determines a total function $[\![e]\!] : S\to V$ from states
to values. Evaluation leaves the state $s=(l,m)$ unchanged. An integer, a
Boolean and $\mathrm{nil}$ each denote themselves. A variable $x$ denotes
$l(x)$ if defined and $\mathrm{nil}$ otherwise.

Evaluate the operands in the same state and use the following rules on their
values. In every case not covered, the result is $\mathrm{nil}$, not a command
error.

- On integers, $+$, $-$, $\times$ and $\le$ have their usual meanings.
- For $i\in I$ and $n,k\in\mathbb Z$, adding $k$ to $(i,n)$ in either order gives $(i,n+k)$. Subtraction accepts the pointer only on the left: $(i,n)-k=(i,n-k)$. Neither operation checks the heap.
- $\mathrm{offset}$ sends $(i,n)$ to $n$. No operation returns $i$ itself.
- Equality tests any two values for equality in the disjoint union $V$. It compares both components of two pointers and returns false for values from different summands, including $\mathrm{nil}$ and $0$.
- $\mathrm{not}$ negates a Boolean. With two Boolean operands, $\mathrm{and}$ gives their conjunction and $\mathrm{or}$ their disjunction.

## Depends on

- [Values and states of the memory-safe language](values-and-states.md)
- [Expressions and commands of the memory-safe language](expressions-and-commands.md)

## Proof depends on

None.

## Sources

- A. Azevedo de Amorim, C. Hriţcu and B. C. Pierce, [*The Meaning of Memory Safety*](https://doi.org/10.1007/978-3-319-89722-6_4), POST 2018, §2, pp. 82–83 (totality and opaque identifiers), and Appendix, pp. 99–101, Fig. 4 (all evaluation cases). See also [arXiv:1705.07354v3](https://arxiv.org/abs/1705.07354v3), §2, pp. 4–5, and Appendix, pp. 20–21, Fig. 4. The addition rule here follows Fig. 4, which includes the integer on the left as well as the pointer on the left, unlike the shorter display in §2.
