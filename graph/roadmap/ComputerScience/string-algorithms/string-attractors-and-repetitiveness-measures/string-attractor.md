# String attractors

Let $T$ be a string of length $n$ whose letters are natural numbers, with positions numbered $0, \dots, n - 1$, and write $T[i..j]$ for the substring of $T$ from position $i$ to position $j$, both included. A finite set $\Gamma$ of natural numbers is a *string attractor* of $T$ if every element of $\Gamma$ is a position of $T$, that is, smaller than $n$, and every substring $T[i..j]$ with $i \le j < n$ has an occurrence $T[i'..j'] = T[i..j]$ with $i' \le j' < n$ that contains some element $k \in \Gamma$, $i' \le k \le j'$. Only nonempty [substrings](../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-problems/substring.md) within $T$ are tested, so the empty set is a string attractor of the empty string.

## Remarks

The size of a smallest string attractor of $T$ is written $\gamma(T)$. [Lower bounds on string attractors](card-le-card-of-is-string-attractor.md) states that every string attractor of a nonempty string has at least one position, and at least as many positions as the string has distinct letters.

## Sources

- D. Kempa and N. Prezza, "At the Roots of Dictionary Compression: String Attractors", Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), arXiv:1710.10964, Definition 3.1, which numbers positions $1, \dots, n$: its position $k$ is position $k - 1$ here, so a set $\Gamma$ is a string attractor here exactly when $\{k + 1 : k \in \Gamma\}$ is one there.
