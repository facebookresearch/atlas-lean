# The four-process MSC graph for relaxed Post correspondence

Let $\Delta=((v_i,w_i))_{i=1}^r$ be a relaxed Post correspondence instance with every component word nonempty. Its graph $G_\Delta$ has distinct initial and terminal vertices, each labelled by the empty message sequence chart, and one vertex labelled by a chart $M_i^b$ for each $1\le i\le r$ and $b\in\{0,1\}$. There is an edge from the initial vertex to each chart vertex, an edge from every chart vertex to every chart vertex including itself, and an edge from each chart vertex to the terminal vertex. There are no other edges.

The charts use four distinct processes $P_1,P_2,P_3,P_4$. Message labels for indices $i$, tags $(i,b)$, and letters of the input alphabet are taken from disjoint sets. An acknowledged send from $P$ to $Q$ is a send followed, after receipt at $Q$, by a return message with the same label, received at $P$. To specify $M_i^b$, list the following exchanges and order the events on each process by their order in the list: $P_1$ makes an acknowledged send of $(i,b)$ to $P_2$; $P_1$ sends $i$ to $P_4$ without acknowledgment; $P_4$ makes an acknowledged send of $(i,b)$ to $P_3$; and $P_2$ makes an acknowledged send to $P_3$ for each successive letter of $v_i$ if $b=0$, or $w_i$ if $b=1$. All channels are FIFO. Each chart vertex has bidirectional communication between $P_1$ and $P_2$, between $P_2$ and $P_3$, and between $P_3$ and $P_4$, so $G_\Delta$ is bounded.

## Depends on

- [MSC graphs](msc-graphs.md)
- [Relaxed Post correspondence](relaxed-post-correspondence.md)

## Proof depends on

None.

## Sources

- Rajeev Alur, Kousha Etessami and Mihalis Yannakakis, "Realizability and verification of MSC graphs", Theoretical Computer Science 331(1):97–114 (2005), doi:10.1016/j.tcs.2004.09.034; authors' manuscript, Section 3.1, construction of the complete MSC graph in the proof of Theorem 1, Figure 3, pp. 10–11.
