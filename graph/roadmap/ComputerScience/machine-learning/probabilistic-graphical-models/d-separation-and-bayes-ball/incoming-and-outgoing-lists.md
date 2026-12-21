# Incoming and outgoing lists for graph searches

For a directed graph with vertex set $\{0,\ldots,n-1\}$ and edge set $E$, the two-list
representation stores two arrays of lists indexed by vertex. At index $i$ the outgoing list
contains one entry $j$ for each $(i,j) \in E$, and the incoming list contains one entry $j$
for each $(j,i) \in E$. A list is empty if there are no edges of the corresponding kind.

In the word-RAM cost convention for this representation, vertex indices and pointers fit in
one word. Reading or writing a word at a given address and comparing two words have constant
cost. A node flag is stored in an array indexed by vertex. Access to a list means obtaining
its reference, not reading all its entries.

## Depends on

- [Directed adjacency graph](../../../graph-algorithms/traversal-and-connectivity/adjacency-list/directed-adjacency.md)
- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Sources

- P. Morin, [*Open Data Structures: An Introduction*](https://www.aupress.ca/app/uploads/120226_99Z_Morin_2013-Open_Data_Structures.pdf), Athabasca University Press, 2013, §1.4, pp. 18–19 (word operations), Chapter 12, pp. 247–248 (indices and node data), §12.2, pp. 252–255 (array of lists, list access and the second array), and §12.3.1, pp. 256–257 (flags and scanning).
- D. Geiger, T. Verma and J. Pearl, [*Identifying Independence in Bayesian Networks*](https://ftp.cs.ucla.edu/pub/stat_ser/r116-reprint.pdf), Networks 20 (1990), §5, Algorithm 2 and the analysis after Theorem 13, pp. 529–530 (incoming and outgoing lists for separation queries).
