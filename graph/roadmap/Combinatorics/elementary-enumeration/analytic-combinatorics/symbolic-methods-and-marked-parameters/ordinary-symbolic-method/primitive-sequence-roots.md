# Primitive roots of the sequences over a class

Let $(A,w)$ be a combinatorial class with no object of size zero and counting series $A(z)=\sum_{n\ge1}|A_n|z^n$. A sequence over $A$ is a finite nonempty list $\sigma=(x_1,\dots,x_\ell)$ of objects of $A$, with length $\ell(\sigma)=\ell$ and size $|\sigma|=\sum_iw(x_i)$; $S$ is the class of sequences over $A$ and $PS\subseteq S$ the class of primitive sequences, those that are not a repetition $\tau^k$ of a shorter sequence $\tau$ with $k\ge2$. A cycle over $A$ is a sequence taken up to rotation; its length and size are those of any representative, and $C$ is the class of cycles over $A$. For a class $X$ of such objects, $X(z,u)=\sum_{x\in X}z^{|x|}u^{\ell(x)}$ is its bivariate series, in $\mathbb Q[u][[z]]$ because an object of size $n$ has length at most $n$.

Every sequence $\sigma$ over $A$ is a repetition $\tau^k$ of a unique primitive sequence $\tau$, its primitive root, with $k\ge1$; the repetition has length $k\ell(\tau)$ and size $k|\tau|$. The bivariate series of the sequences over $A$ is

$$S(z,u)=\frac{uA(z)}{1-uA(z)}=\sum_{k\ge1}PS(z^k,u^k).$$

**Proof route** (Appendix A.4, pp. 729–730).

- A sequence over $A$ is a nonempty word over the alphabet whose letters are the objects of $A$, so the [unique primitive root of a word](../../../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/unique-primitive-root.md) applies: $(\tau,k)\mapsto\tau^k$ is a bijection from $PS\times\{1,2,\dots\}$ onto $S$ that multiplies size and length by $k$. This gives $S(z,u)=\sum_{k\ge1}PS(z^k,u^k)$.
- The closed form is [the ordinary marked series of sequences](../marked-generating-functions/marked-sequences.md) with $d=1$ and $\xi\equiv1$ on $A$: the marked series of $A$ is $H=uA(z)$, the marked series of all lists, including the empty list, is $(1-H)^{-1}$, and that of the nonempty lists is $(1-H)^{-1}-1=uA(z)/(1-uA(z))$.
- Formal summability: $PS(z^k,u^k)$ has $z$-order at least $k$.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Sequence construction for unlabelled classes](sequence-construction.md)
- [Primitive word](../../../../combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)
- [Ordinary generating function of a marked class](../marked-generating-functions/ordinary-marked-series.md)

## Proof depends on

- [Unique primitive root of a word](../../../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/unique-primitive-root.md)
- [Ordinary marked series of sequences](../marked-generating-functions/marked-sequences.md), for $S(z,u)=uA(z)/(1-uA(z))$ with the length as the mark

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, pp. 729–730 (the sequence class $\operatorname{SEQ}_{\ge1}(A)$ and its primitive sequences; the bivariate series $S(z,u)=uA(z)/(1-uA(z))$ and the equation $S(z,u)=\sum_{k\ge1}PS(z^k,u^k)$, which expresses that every sequence has a primitive root)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
