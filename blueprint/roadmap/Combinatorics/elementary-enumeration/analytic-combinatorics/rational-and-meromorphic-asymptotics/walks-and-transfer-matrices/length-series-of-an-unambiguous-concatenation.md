# Length series of an unambiguous concatenation

This page concerns the concatenation of two languages over a finite alphabet in which every word splits in only one way. It asks how the length series of the concatenation relates to those of its two factors.

For a language $L$ over a finite alphabet $\Sigma$, $\operatorname{countAtLength}(L,n)$ is the number of words of length $n$ in $L$. The length series of $L$ is the formal power series $L(z)=\sum_{n\ge0}\operatorname{countAtLength}(L,n)z^n$. For languages $L$ and $M$ over $\Sigma$, the concatenation $LM$ is the set of words $uv$ with $u\in L$ and $v\in M$. A decomposition of a word $w$ of $LM$ into an $L$ word and an $M$ word is a pair $(u,v)$ with $u\in L$, $v\in M$ and $w=uv$.

**Lemma.** If each word of $LM$ has one decomposition into an $L$ word and an $M$ word, the length series of $LM$ is $L(z)M(z)$.

## Depends on

- [Count At Length](../../../../../TheoryOfComputation/undecidable-problems/extended-finite-automata/count-at-length.md)

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.3.1, (11)–(12), printed p. 301](https://ac.cs.princeton.edu/home/AC.pdf).
