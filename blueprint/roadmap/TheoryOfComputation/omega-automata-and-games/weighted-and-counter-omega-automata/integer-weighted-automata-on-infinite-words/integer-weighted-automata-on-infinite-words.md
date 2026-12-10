# Integer weighted automata on infinite words

An integer weighted automaton reads an infinite word along a nondeterministic run whose transitions carry integer weights, and accepts the word when some prefix of some run ends in a final state with total weight zero.

Let $Q$ be a type of states and $A$ a type of letters, let $\sigma\subseteq Q\times A\times Q\times\mathbb Z$ be a transition relation, $q_0\in Q$ an initial state and $F\subseteq Q$ a set of final states. A [run](is-run.md) on an infinite word $w=a_0a_1\cdots$ is a sequence of states $q_0,q_1,\dots$ starting at $q_0$ and of weights $z_0,z_1,\dots$ with $(q_j,a_j,q_{j+1},z_j)\in\sigma$ for every $j$. The prefix through transition $n$ has [weight](prefix-weight.md) $z_0+\cdots+z_n$ and reaches $q_{n+1}$. The language of the automaton is

$$
L(\mathcal A)=\{w\in A^\omega:\ \text{some run on }w\text{ has a prefix of weight }0\text{ that reaches a state of }F\}.
$$

Acceptance asks for a single zero-weight prefix, so it is a reachability condition along infinite runs rather than a Büchi condition. The source considers finite automata $\mathcal A=(Q,A,\sigma,q_0,F)$ with a finite alphabet that are complete (every state has at least one transition on every letter); the language above is defined without these assumptions. [Reverse acceptance](reverse-language.md) and [universality](is-universal.md) have pages of their own.

## Sources

- Vesa Halava, Tero Harju, Reino Niskanen and Igor Potapov, "Weighted automata on infinite words in the context of Attacker–Defender games", *Information and Computation* 255, 2017, pp. 27–44, doi:[10.1016/j.ic.2017.05.001](https://doi.org/10.1016/j.ic.2017.05.001); read in arXiv:1411.4796v3 ([arXiv](https://arxiv.org/abs/1411.4796v3)), whose numbering is used: Section 2 (Notations and Definitions).
