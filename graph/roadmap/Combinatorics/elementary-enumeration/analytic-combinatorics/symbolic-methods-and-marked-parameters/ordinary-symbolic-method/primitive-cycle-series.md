# Bivariate series of the primitive cycles over a class

Let $(A,w)$ be a combinatorial class with no object of size zero and counting series $A(z)=\sum_{n\ge1}|A_n|z^n$. A sequence over $A$ is a finite nonempty list $\sigma=(x_1,\dots,x_\ell)$ of objects of $A$, with length $\ell(\sigma)=\ell$ and size $|\sigma|=\sum_iw(x_i)$; $S$ is the class of sequences over $A$ and $PS\subseteq S$ the class of primitive sequences, those that are not a repetition $\tau^k$ of a shorter sequence $\tau$ with $k\ge2$. A cycle over $A$ is a sequence taken up to rotation; its length and size are those of any representative, and $C$ is the class of cycles over $A$. For a class $X$ of such objects, $X(z,u)=\sum_{x\in X}z^{|x|}u^{\ell(x)}$ is its bivariate series, in $\mathbb Q[u][[z]]$ because an object of size $n$ has length at most $n$. A cycle is primitive if all its linear representations are primitive, and $PC$ is the class of primitive cycles over $A$.

For every $n$ and $\ell\ge1$ each primitive cycle of length $\ell$ has exactly $\ell$ linear representations, which are distinct primitive sequences, and every primitive sequence represents exactly one primitive cycle; hence $[z^nu^\ell]PC(z,u)=\ell^{-1}[z^nu^\ell]PS(z,u)$, that is, $PC(z,u)=\int_0^uPS(z,v)\,dv/v$ termwise in $u$. Consequently

$$PC(z,u)=\sum_{k\ge1}\frac{\mu(k)}{k}\log\frac{1}{1-u^kA(z^k)},$$

where $\mu$ is the Möbius function and the logarithm is expanded formally at a series with constant coefficient one.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Cycle construction for unlabelled classes](cycle-construction.md)
- [Primitive word](../../../../combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)
- [Ordinary generating function of a marked class](../marked-generating-functions/ordinary-marked-series.md)
- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md)

## Proof depends on

- [Bivariate series of the primitive sequences over a class](primitive-sequence-series.md)
- [Primitivity via distinct rotations](../../../../combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word-iff-nodup-cyclic-permu.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, p. 730 (a cycle is primitive if all its linear representations are primitive; the exact $\ell$-to-1 correspondence between primitive $\ell$-cycles and primitive $\ell$-sequences; the transformation $u\mapsto u/\ell$, that is, $PC(z,u)=\int_0^uPS(z,v)\,dv/v$, and term-wise integration)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
