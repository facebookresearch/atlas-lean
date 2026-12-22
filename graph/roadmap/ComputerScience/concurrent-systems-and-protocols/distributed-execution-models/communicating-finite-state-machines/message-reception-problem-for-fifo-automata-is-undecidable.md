# The message reception problem for FIFO automata is undecidable

Let $\mathcal{A}$ be a [FIFO automaton](fifo-automata.md) over a finite message alphabet $\Sigma$, with set of traces $\operatorname{Tr}(\mathcal{A})$. The automaton is good for reduction if its only stable trace is the empty trace $\varepsilon$.

The message reception problem takes as input a FIFO automaton $\mathcal{A}$ and a distinguished message $m\in\Sigma$, and asks whether there exists a trace $\tau$ such that $\tau\cdot ?m\in\operatorname{Tr}(\mathcal{A})$, where $?m$ is the action of receiving $m$. This problem is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), already for FIFO automata that are good for reduction.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [FIFO automata and their traces](fifo-automata.md)

## Proof depends on

None.

## Expansion

- Prove that it is undecidable, given a finite set of tiles $T$, an initial tile $t_0\in T$, a final tile $t_F\in T$, and horizontal and vertical compatibility relations $H,V\subseteq T\times T$ such that some tile $\bullet\in T$ satisfies $(t,\bullet)\in H\cap V$ for every $t\in T$, whether there is an integer $n\ge 1$ for which an $n$-tiling exists. Here an $n$-tiling is a function $f:\mathbb{N}\times\{1,\ldots,n\}\to T$, with $\mathbb{N}=\{0,1,\ldots\}$, such that $f(0,1)=t_0$, there exist $i_F\in\mathbb{N}$ and $j_F\in\{1,\ldots,n\}$ with $f(i_F,j_F)=t_F$, $(f(i,j),f(i,j+1))\in H$ for every $i\in\mathbb{N}$ and $j\in\{1,\ldots,n-1\}$, and $(f(i,j),f(i+1,j))\in V$ for every $i\in\mathbb{N}$ and $j\in\{1,\ldots,n\}$ (used without proof in Finkel and Lozes, 2023, arXiv:1702.07213v7, proof of Lemma 3.3, citing Lewis and Papadimitriou, 1998).

## Sources

- Alain Finkel and Etienne Lozes, "Synchronizability of communicating finite state machines is not decidable", *Logical Methods in Computer Science* 19(4), article 33, 2023, <https://doi.org/10.46298/lmcs-19(4:33)2023>; arXiv:1702.07213v7, <https://arxiv.org/abs/1702.07213v7>, the journal version: Section 3.1, Definition 3.1 and Lemma 3.3; Section 3.4, Definition 3.12 and the remark after it.
- arXiv:1702.07213v7 (2023), read; published as *Logical Methods in Computer Science* 19(4), article 33, 2023.
