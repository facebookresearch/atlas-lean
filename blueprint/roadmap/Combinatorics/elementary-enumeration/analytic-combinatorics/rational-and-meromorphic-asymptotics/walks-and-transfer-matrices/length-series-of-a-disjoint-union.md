# Length series of a disjoint union

This page concerns two languages over a finite alphabet that share no word. It asks how the length series of their union relates to the length series of the two languages.

For a language $L$ over a finite alphabet $\Sigma$, $\operatorname{countAtLength}(L,n)$ is the number of words of length $n$ in $L$. The length series of $L$ is the formal power series $L(z)=\sum_{n\ge0}\operatorname{countAtLength}(L,n)z^n$. Two languages $L$ and $M$ over $\Sigma$ are disjoint when no word lies in both. Their union $L\cup M$ is then a disjoint union.

**Lemma.** Disjoint union gives the sum of the length series. If $L$ and $M$ are disjoint languages over $\Sigma$, the length series of $L\cup M$ is $L(z)+M(z)$.

## Depends on

- [Count At Length](../../../../../TheoryOfComputation/undecidable-problems/extended-finite-automata/count-at-length.md)

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.3.1, (11)–(12), printed p. 301](https://ac.cs.princeton.edu/home/AC.pdf).
