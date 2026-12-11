# Fixed-budget empirical recommendation on reward stacks

For $k\ge1$ arms and a budget
$n$, the $m$-th zero-based entry on arm $i$ is the reward of its $(m+1)$-st pull. Score each arm
by the mean of its first $\lfloor n/k\rfloor+\mathbf{1}\{i\lt n\bmod k\}$ entries; an empty mean is
zero. Recommend the least arm of maximum score.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401, [authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf), Algorithm 20 (p. 404), up to a cyclic relabeling that starts the allocation at arm zero. The source permits any maximizer.
