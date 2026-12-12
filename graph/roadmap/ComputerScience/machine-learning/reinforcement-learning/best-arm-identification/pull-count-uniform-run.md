# Counts on a cyclic run

For $k\ge1$ arms and any reward stacks, consider the history of
the first $n$ rounds of the run playing arm $t\bmod k$ at each zero-based round $t$. Arm $i$ is
played $\lfloor n/k\rfloor$ times, plus once more if $i\lt n\bmod k$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401, [authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf), Algorithm 20 (p. 404).
