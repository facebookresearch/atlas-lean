# Length series of an unambiguous star

This page concerns the Kleene star of a language over a finite alphabet in which every word factors in only one way. It asks how the length series of the star relates to the length series of the starred language.

For a language $L$ over a finite alphabet $\Sigma$, $\operatorname{countAtLength}(L,n)$ is the number of words of length $n$ in $L$. The length series of $L$ is the formal power series $L(z)=\sum_{n\ge0}\operatorname{countAtLength}(L,n)z^n$. The star $L^*$ is the set of all words $u_1u_2\cdots u_k$ with $k\ge0$ and every $u_i\in L$. The empty word is the case $k=0$. An ordered factorisation of a word $w$ into words of $L$ is such a sequence $(u_1,\dots,u_k)$ with $w=u_1\cdots u_k$.

When $L$ excludes the empty word, $L(z)$ has constant term $0$. The formal inverse $(1-L(z))^{-1}$ is then the formal power series $S(z)$ with $(1-L(z))S(z)=1$, namely $\sum_{k\ge0}L(z)^k$.

**Lemma.** If $L$ excludes the empty word and every word in $L^*$ has a unique ordered factorisation into words of $L$, with zero factors allowed, the length series of $L^*$ is the formal inverse $(1-L(z))^{-1}$.

## Depends on

- [Count At Length](../../../../../TheoryOfComputation/undecidable-problems/extended-finite-automata/count-at-length.md)

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.3.1, (11)–(12), printed p. 301](https://ac.cs.princeton.edu/home/AC.pdf).
