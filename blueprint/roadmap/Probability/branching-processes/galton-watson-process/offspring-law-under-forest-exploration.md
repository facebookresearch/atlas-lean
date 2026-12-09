# Independent offspring in breadth-first forest exploration

Let $k\ge1$ and let $\nu$ be a probability law on $\mathbb N=\{0,1,\ldots\}$. Realize $k$ independent [labelled Galton–Watson trees](ulam-harris-labelled-galton-watson-trees-and-pro.md) with law $\nu$ from independent offspring variables $\xi_u\sim\nu$, one for each potential vertex label. Give each root its own first letter $1,\ldots,k$. Initially put the roots in a queue in order. At each step remove the first vertex, reveal its offspring number, and append its children in order of their child labels. This visits the vertices in order of generation and then lexicographic order within a generation.

Let $X_i$ be the offspring number revealed at step $i$ if the queue is nonempty before that step. Otherwise use $X_i=Y_i$, where $(Y_i)_{i\ge1}$ is a sequence of independent variables of law $\nu$, independent of the entire labelled offspring array. The queue stays empty once exhausted; using $Y_i$ does not add vertices. Then $(X_i)_{i\ge1}$ is an independent sequence with common law $\nu$. This description does not condition on the eventual size or on extinction.

## Depends on

- [Labelled Galton–Watson trees and projection to generation counts](ulam-harris-labelled-galton-watson-trees-and-pro.md)

## Expansion

- Define the queue recursively and show that the next label, or the fact that the queue is empty, is determined by the earlier revealed counts. Establish that each label is removed at most once and that a FIFO queue visits a whole generation before the next one.
- For each deterministic history of counts of length $i-1$, replay the queue with that history. The event of this history prescribes only the coordinates of $\xi$ and $Y$ used in the earlier steps. In particular it imposes no constraint on the next chosen coordinate: it is either a distinct, previously unqueried $\xi_u$, or the unused $Y_i$. By independence, adjoining $X_i=a$ multiplies the probability of this history by $\nu(\{a\})$. This argument also handles zero-probability histories without conditioning on them. Induct on the length and use countability to identify the finite-dimensional product laws.

## Sources

- R. van der Hofstad, [*Random Graphs and Complex Networks*, Vol. I](https://rhofstad.win.tue.nl/NotesRGCN.pdf), §3.3, pp. 90–92, Figure 3.4 and the proof of Lemma 3.6 (breadth-first reveal and independence of an uninspected offspring number, with one ancestor); §3.5, pp. 97–98, (3.5.2) and the paragraph after Theorem 3.14 (the i.i.d. offspring walk started with $k$ ancestors).
- J. Pitman, [*Combinatorial Stochastic Processes*](https://www.cmat.edu.uy/~mordecki/digital-library/Pitman.Volume%201875_2006%20Ecole%20Saint-Flour%20XXXII%20-%202002%20Pitman/08_random_walks_and_random_forests_121-141.pdf), LNM 1875 (2006), §6.2, Lemma 6.3 and the discussion preceding (6.17) (plane forests and the queue interpretation). Here the initial queue contains all $k$ roots, and fresh copies extend the sequence after it empties.
