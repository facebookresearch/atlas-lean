# Ordinary generating function of a sequence class

Let $X$ be a combinatorial class without size-zero objects. Write $F(t)=\sum_{n\ge0}|X_n|t^n$ for its counting series, interpreting the counts in $\mathbb Z[[t]]$. The sequence construction on such classes is admissible, and the class of finite lists over $X$ has counting series $(1-F(t))^{-1}$, with the inverse taken in formal power series. Here $1-F(t)$ is a unit of $\mathbb Z[[t]]$, since its constant coefficient is $1$.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Admissible construction on combinatorial classes](admissible-construction.md)
- [Sequence construction for unlabelled classes](sequence-construction.md)

## Proof depends on

- [Counting series of a sequence class by length](sequence-series-by-length.md)
- [Formal geometric series with zero constant coefficient](../../../../../RingTheory/formal-power-series/majorants-convergence-and-coefficient-bounds/formal-geometric-series.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.2, Theorem I.1, p. 27 (the translation $A=\mathrm{SEQ}(B)\Rightarrow A(z)=1/(1-B(z))$ and the proviso "For the sequence, powerset, multiset, and cycle translations, it is assumed that $B_0=\emptyset$") and its proof, "Sequence construction", p. 28 (the geometric sum "converges in the sense of formal power series since $[z^0]B(z)=0$")](https://ac.cs.princeton.edu/home/AC.pdf); [Appendix A.5, p. 731 (the sum of all the powers $f^k$ with $k$ at least $0$ exists whenever $f_0=0$, and is the quasi-inverse $(1-f)^{-1}$)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
