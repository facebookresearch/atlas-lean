# One-hot control in simultaneous counter instructions

Let $P$ be a [deterministic two-register Minsky program](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) and let $a,b$ be two configuration triples. Let $L$ be the finite set of all source and destination labels of $P$, including both destinations of each conditional instruction, together with the labels of $a$ and $b$. A label need not have an outgoing instruction.

Use [simultaneous counter instructions](simultaneous-counter-instructions.md) in dimension $2+|L|$. Encode a triple with $s\in L$ by

$$
E(s,m,n)=(m,n,e_s),
$$

where $e_s$ has a single $1$ at $s$ and zeros at the other labels, in increasing label order. The symbol `Z` requires a zero counter and leaves it zero. The integer update $0$ leaves any counter unchanged.

Form a set of instructions as follows. An increment gives one instruction with register update $+1$ on the chosen register. A conditional decrement gives two instructions: update $-1$ with the positive branch's destination, and `Z` with the zero branch's destination. In each case the other register has update $0$. For a branch from $s$ to $t$, append these control entries to the two register entries:

- If $s\ne t$, put $-1$ at $s$, $+1$ at $t$ and $0$ elsewhere.
- If $s=t$, put $0$ at $s$ and `Z` at every other label.

**Lemma.** For each configuration $c$ with label in $L$, the successors of $E(c)$ are exactly the vectors $E(c')$ for atomic successors $c'$ of $c$ in $P$. For every $k\ge 0$, applying $E$ to each configuration gives a bijection between the length-$k$ runs from $a$ to $b$ and those from $E(a)$ to $E(b)$, with runs viewed as sequences of configurations. In particular the empty run is allowed exactly when the endpoints agree.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Counter machines with simultaneous updates and zero tests](simultaneous-counter-instructions.md)

## Proof depends on

None.

## Expansion

The step correspondence must account for all successors of an encoded configuration, not just those already known to be encodings. Include self-loops, a single control label and labels with no rule.

## Sources

The exact correspondence for steps and runs is derived here. The following reference is for the simulation by additional counters.

- A. Ghosh, P. Hofman and S. Lasota, [*Orbit-finite linear programming*](https://arxiv.org/abs/2302.00802v4), §9, p. 28, paragraph after (41) and footnote 9 (not read; unverified).
