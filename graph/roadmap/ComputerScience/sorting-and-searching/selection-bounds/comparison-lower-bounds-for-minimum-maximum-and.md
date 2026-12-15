# Comparison lower bounds for minimum, maximum and second largest

In the comparison model, for $n \ge 2$ distinct keys $x_1, \dots, x_n$:

- every algorithm that finds the maximum makes at least $n - 1$ comparisons in the worst case, and a linear scan that maintains the current maximum makes $n - 1$;
- every algorithm that finds both the minimum and the maximum makes at least $\lceil 3n/2 \rceil - 2$ comparisons in the worst case, and this is attained by comparing the $\lfloor n/2 \rfloor$ consecutive pairs $x_{2i-1}, x_{2i}$, putting the smaller key of each pair into a set $S$ and the larger into a set $L$ (and $x_n$ into both when $n$ is odd), and then finding the minimum of $S$ and the maximum of $L$;
- finding the second largest key requires exactly $n + \lceil \log_2 n \rceil - 2$ comparisons in the worst case.

## Depends on

- [Comparison trees](../algorithm-analysis-models/comparison-trees.md)

## Sources

- J. Erickson, *Algorithms*, lecture notes, "Lecture 12: Lower Bounds" [Fa'13] (revision © 2018), §12.6 (the maximum: the linear scan and the adversary argument that "any algorithm must perform at least n − 1 comparisons"), <https://jeffe.cs.illinois.edu/teaching/algorithms/notes/12-lowerbounds.pdf>, archived at <https://web.archive.org/web/20261023130424/https://jeffe.cs.illinois.edu/teaching/algorithms/notes/12-lowerbounds.pdf>
- J. Erickson, *Algorithms*, lecture notes, "Lecture 13: Adversary Arguments" [Fa'13] (revision © 2018), §13.7 (the minimum and the maximum: the pairing algorithm and the adversary argument for $\lceil 3n/2 \rceil - 2$) and Exercise 5 ("finding the second largest element in an n-element array requires exactly n − 2 + ⌈lg n⌉ comparisons in the worst case"), <https://jeffe.cs.illinois.edu/teaching/algorithms/notes/13-adversary.pdf>, archived at <https://web.archive.org/web/20261120045041/https://jeffe.cs.illinois.edu/teaching/algorithms/notes/13-adversary.pdf>
