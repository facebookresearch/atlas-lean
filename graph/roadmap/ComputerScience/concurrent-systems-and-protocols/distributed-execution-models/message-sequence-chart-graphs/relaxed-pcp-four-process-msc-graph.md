# Four-process MSC graph of a relaxed Post correspondence instance

Let $\Delta=(v_i,w_i)_{i=1}^r$ be a relaxed Post correspondence instance. Set $u_{i,0}=v_i$ and $u_{i,1}=w_i$ for $1\le i\le r$. Use four distinct processes $P_1,P_2,P_3,P_4$ and distinguish the message types for indices, index–bit pairs, and word letters. An acknowledged transmission of a message from one process to another consists of the message and a reply carrying the same value; the receiver sends the reply after receiving the message. For each $1\le i\le r$ and $b\in\{0,1\}$, define a chart by listing the exchanges in order and retaining that order on each process separately: $P_1$ sends $(i,b)$ to $P_2$ with acknowledgment; $P_1$ sends $i$ to $P_4$ without acknowledgment; $P_4$ sends $(i,b)$ to $P_3$ with acknowledgment; and $P_2$ sends the letters of $u_{i,b}$ to $P_3$ in order, with an acknowledgment for each letter. An empty word contributes no letter exchanges. The MSC graph has one vertex for each of these charts and two additional vertices labeled by the empty chart, one initial and one terminal. There is an edge from the initial vertex to each chart vertex, an edge between every ordered pair of chart vertices including loops, and an edge from each chart vertex to the terminal vertex. There are no other edges.

## Depends on

- [Relaxed Post correspondence](relaxed-post-correspondence.md)
- [Chart Data](chart-data.md)
- [MSC graphs](msc-graphs.md)

## Proof depends on

None.

## Sources

- Rajeev Alur, Kousha Etessami and Mihalis Yannakakis, "Realizability and verification of MSC graphs", Theoretical Computer Science 331(1):97–114 (2005), doi:10.1016/j.tcs.2004.09.034, Section 3.1, proof of Theorem 1, construction preceding Claim 1 and Figure 3, authors' manuscript pp. 10–11.
