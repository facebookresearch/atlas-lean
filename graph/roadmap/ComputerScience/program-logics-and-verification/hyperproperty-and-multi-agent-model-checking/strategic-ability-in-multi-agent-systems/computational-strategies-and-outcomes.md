# Computational strategies and their outcomes

Fix a model template $\mathcal M$, a game $M$ in it and a player $a$. A *computational strategy* in $M$ is a deterministic Turing machine with one input tape and one output tape. For every nonempty finite word of observations of $a$ it must output an action available at the last observation. The input is the entire word, not just its final letter. The machine must halt on every input, even one that does not encode such a word.

A *general computational strategy* has two input tapes and one output tape. The first input is an explicit game $M\in\mathcal M$, not an index for it. The second is the observation word. The same deterministic machine must halt on all inputs and make a legal choice on every such pair. Fixing the game gives a strategy in that game. Games, observation lists and output actions use the template representation.

For a coalition $A\subseteq I$, use one machine per member, each reading only that member's observations of play. Given the resulting tuple $s$ in $M$, its *outcomes* are all infinite state sequences starting at $q_0$ such that at each step $j\ge 0$ some available profile $b$ satisfies

$$
q_{j+1}=t(q_j,b),\qquad
b_a=s_a([q_0]_a,\ldots,[q_j]_a)\quad(a\in A).
$$

Players outside $A$ may choose any available actions. For $A=\varnothing$ the tuple is empty and there is no restriction beyond legality of the profile and the transition.

## Depends on

- [Model templates for computational strategies](model-templates-for-computational-strategies.md)

## Proof depends on

None.

## Sources

- Catalin Dima and Wojciech Jamroga, *Computationally Feasible Strategies*, AAMAS 2023, version read: [arXiv:2310.17234v1](https://arxiv.org/pdf/2310.17234v1), §2 (PDF p. 2, observation words and recall); §3.2, Definitions 3.3, 3.5 and 3.6 and Remark 1 (PDF p. 3, machines, encodings, coalitions and outcomes); §4.2 after Theorem 4.5 (PDF p. 6, termination outside the intended domain).
