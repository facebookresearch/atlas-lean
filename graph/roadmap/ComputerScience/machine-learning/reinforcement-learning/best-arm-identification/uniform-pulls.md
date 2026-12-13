# Balanced exploration counts

For a budget $n$ and an arm $i$ numbered from $0$ to $k-1$,
the assigned count is $\lfloor n/k\rfloor+\mathbf{1}\{i\lt n\bmod k\}$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401, [authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf), Algorithm 20 (p. 404) (cyclic allocation up to a cyclic relabeling of the arms).
