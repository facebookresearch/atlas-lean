# Strict threshold emptiness for probabilistic finite automata

The input is a rational threshold $\lambda$ and a probabilistic finite automaton $M$ with finite alphabet $\Sigma$, finite state set $Q$, start state $s\in Q$, and a single accepting state $f\in Q$. For each $a\in\Sigma$, the transition matrix $P_a$ has nonnegative rational entries indexed by $Q\times Q$, each row sums to $1$, and $P_a(f,f)=1$. For a word $w=a_1\cdots a_n$ of length $n\ge 0$ over $\Sigma$, its acceptance probability is $p_M(w)=(P_{a_1}\cdots P_{a_n})_{s,f}$, with the identity matrix as the empty product. The problem is to determine whether the strict cut-point language $\{w\in\Sigma^*:p_M(w)>\lambda\}$ is empty, where $\Sigma^*$ includes all finite words, including the empty word. In string-existence form, the question is whether this language is nonempty.

## Depends on

- [Probabilistic automata and cut-point languages](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

None.

## Sources

- O. Madani, S. Hanks, and A. Condon, "On the Undecidability of Probabilistic Planning and Infinite-Horizon Partially Observable Markov Decision Problems", AAAI (1999), §2, automaton and word-acceptance definitions preceding Definition 1, and Definition 1. <https://cdn.aaai.org/AAAI/1999/AAAI99-077.pdf>
