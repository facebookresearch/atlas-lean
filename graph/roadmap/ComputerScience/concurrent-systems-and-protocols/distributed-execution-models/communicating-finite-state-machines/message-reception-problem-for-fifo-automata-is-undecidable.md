# The message reception problem for FIFO automata is undecidable

Let $\Sigma$ be a finite message alphabet and put $\operatorname{Act}(\Sigma)=\{!a,?a\mid a\in\Sigma\}$. A FIFO automaton is a finite-state [automaton](mailbox-systems-of-communicating-automata/automaton.md) $\mathcal{A}=(Q,\operatorname{Act}(\Sigma),\delta,q_0)$ with all states accepting, where $q_0\in Q$ is the initial state and $\delta\subseteq Q\times\operatorname{Act}(\Sigma)\times Q$ is its transition relation.

A configuration is a pair $(q,w)\in Q\times\Sigma^*$, with initial configuration $(q_0,\varepsilon)$, where $\varepsilon$ is the empty word. A [transition](mailbox-systems-of-communicating-automata/transition.md) $(q,!a,q')\in\delta$ sends $(q,w)$ to $(q',wa)$; a transition $(q,?a,q')\in\delta$ sends $(q,aw)$ to $(q',w)$. A trace is a finite sequence of actions executable from the initial configuration; write $\operatorname{Tr}(\mathcal{A})$ for the set of traces. A configuration is stable if its queue is empty, and a trace is stable if it ends in a stable configuration. The automaton is good for reduction if its only stable trace is $\varepsilon$.

The message reception problem takes as input a FIFO automaton $\mathcal{A}$ and a distinguished message $m\in\Sigma$, and asks whether there exists a trace $\tau$ such that $\tau\cdot ?m\in\operatorname{Tr}(\mathcal{A})$. This problem is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), already for FIFO automata that are good for reduction.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Automaton](mailbox-systems-of-communicating-automata/automaton.md)
- [Transition](mailbox-systems-of-communicating-automata/transition.md)

## Proof depends on

None.

## Expansion

- Prove that it is undecidable, given a finite set of tiles $T$, an initial tile $t_0\in T$, a final tile $t_F\in T$, and horizontal and vertical compatibility relations $H,V\subseteq T\times T$ such that some tile $\bullet\in T$ satisfies $(t,\bullet)\in H\cap V$ for every $t\in T$, whether there is an integer $n\ge 1$ for which an $n$-tiling exists. Here an $n$-tiling is a function $f:\mathbb{N}\times\{1,\ldots,n\}\to T$, with $\mathbb{N}=\{0,1,\ldots\}$, such that $f(0,1)=t_0$, there exist $i_F\in\mathbb{N}$ and $j_F\in\{1,\ldots,n\}$ with $f(i_F,j_F)=t_F$, $(f(i,j),f(i,j+1))\in H$ for every $i\in\mathbb{N}$ and $j\in\{1,\ldots,n-1\}$, and $(f(i,j),f(i+1,j))\in V$ for every $i\in\mathbb{N}$ and $j\in\{1,\ldots,n\}$ (used without proof in Finkel and Lozes, 2023, proof of Lemma 3.3, citing Lewis and Papadimitriou, 1998).

## Sources

- Alain Finkel and Etienne Lozes, "Synchronizability of communicating finite state machines is not decidable", *Logical Methods in Computer Science* 19(4), article 33, 2023, <https://doi.org/10.46298/lmcs-19(4:33)2023>; arXiv:1702.07213v7, <https://arxiv.org/abs/1702.07213v7>, the journal version: Section 3.1, Definition 3.1 and Lemma 3.3; Section 3.4, Definition 3.12 and the remark after it.
