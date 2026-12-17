# Paired sending and receiving force equal channel words

Let $a,b,c$ be three distinct processes. Each process has a finite linearly ordered sequence of send and receive events, each labeled with a peer different from the process itself and a symbol from a finite message alphabet. For each ordered pair $(p,q)$ of distinct processes, there is an order-preserving bijection from sends by $p$ labeled with peer $q$ to receives by $q$ labeled with peer $p$, with the same symbol at each matched pair. The directed graph with arcs from each local event to its immediate successor and from each send to its matched receive is acyclic. The word sent or received on a channel is the sequence of symbols of its send or receive events in the corresponding local order. Suppose each of $b$ and $c$ sends the same word to both of its peers, and each of $a,b,c$ receives the same word from both of its peers. Then the word sent by $a$ to $b$ equals the word sent by $a$ to $c$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Cinzia Di Giusto, Davide Ferré, Étienne Lozes and Nicolas Nisse, "Weakly Synchronous Systems with Three Machines Are Turing Powerful", Reachability Problems (RP 2023), LNCS 14235, 2023, doi:10.1007/978-3-031-45286-4_3; arXiv:2308.10578v1, Appendix C, Lemma C.6, p. 20.
