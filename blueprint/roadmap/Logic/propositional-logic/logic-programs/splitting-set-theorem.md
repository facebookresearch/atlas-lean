# Splitting set theorem

Let $U$ be a [splitting set](splitting-set-of-a-ground-normal-program.md) of a finite ground normal program $P$. Write $b_U(P)$ for the rules whose heads lie in $U$, and $e_U(P\setminus b_U(P),X)$ for the [residual top program at an interpretation $X$ of the bottom](residual-program-above-a-splitting-set.md).

If $U$ splits $P$, then a set $M$ of atoms is a [stable model](../../../TheoryOfComputation/np-hard-problems-beyond-graphs/constraint-satisfaction-and-logic-problems/stable-model-existence/is-stable-model.md) of $P$ if and only if $M = X \cup Y$ where $X$ is a stable model of $b_U(P)$ and $Y$ is a stable model of $e_U(P \setminus b_U(P), X)$.

So a program can be solved in layers: first the bottom, then the top evaluated at each stable model of the bottom. For example, $P = \{p \leftarrow \mathrm{not}\ q,\ q \leftarrow \mathrm{not}\ p,\ r \leftarrow p\}$ is split by $U = \{p, q\}$. The bottom has the stable models $\{p\}$ and $\{q\}$. For $X = \{p\}$ the evaluated top is $\{r \leftarrow\}$, with stable model $\{r\}$; for $X = \{q\}$ it is empty. So the stable models of $P$ are $\{p, r\}$ and $\{q\}$. The theorem is due to V. Lifschitz and H. Turner (1994).

## Proof

Write $B=b_U(P)$ and $T=P\setminus B$. For any set $M$ of atoms, put $X=M\cap U$ and $Y=M\setminus U$, so the [reduct](../../../TheoryOfComputation/np-hard-problems-beyond-graphs/constraint-satisfaction-and-logic-problems/stable-model-existence/reduct.md) is $P^M=B^X\cup T^M$: every negative body atom of $B$ is in $U$. Let $Q=e_U(T,X)^Y$. Since $X\subseteq U$ and $Y\cap U=\varnothing$, a rule of $T$ survives in $Q$ exactly when its negative body is disjoint from $M$ and its positive body meets $U$ only inside $X$, so $Q$ consists of the rules $a\leftarrow \mathit{pos}\setminus U$ for the rules $a\leftarrow \mathit{pos}$ of $T^M$ with $\mathit{pos}\cap U\subseteq X$. Let $L$ be the [least model](../../../ComputerScience/programming-languages/synchronous-and-logic-programming/effects-modules-and-logic-programming/part-03/least-herbrand-model-of-a-definite-logic-program.md) of $P^M$.

1. $L\cap U$ is the least model of $B^X$. It is a model of $B^X$, since $B^X\subseteq P^M$ and $B^X$ has its heads in $U$. Hence the least model of $B^X$ lies in $L$. Conversely, (the least model of $B^X$) $\cup\,(L\setminus U)$ is a model of $P^M$: the rules of $B^X$ have all their atoms in $U$, and a rule of $T^M$ whose body lies in this set has its body in $L$ and its head outside $U$. So this set contains $L$.
2. If $L\cap U=X$, then $L\setminus U$ is the least model of $Q$. It is a model of $Q$: if $\mathit{pos}\setminus U\subseteq L\setminus U$ and $\mathit{pos}\cap U\subseteq X$, then $\mathit{pos}\subseteq L$, so the head, which is outside $U$, is in $L\setminus U$. Conversely, $X\cup(\text{least model of }Q)$ is a model of $P^M$. A rule of $B^X$ whose body lies in it has its body in $X$, and $X=L\cap U$ is a model of $B^X$. A rule $a\leftarrow\mathit{pos}$ of $T^M$ whose body lies in it has $\mathit{pos}\cap U\subseteq X$, so $a\leftarrow\mathit{pos}\setminus U$ is in $Q$ and $a$ is in the least model of $Q$. So this set contains $L$.

If $M$ is stable, then $M=L$. By item 1, $X$ is the least model of $B^X$, so $X$ is a stable model of $B$. By item 2, $Y$ is the least model of $Q$, so $Y$ is a stable model of $e_U(T,X)$.

Conversely, let $X$ be a stable model of $B$, so that $X\subseteq U$, and $Y$ a stable model of $e_U(T,X)$, so that $Y\cap U=\varnothing$. Take $M=X\cup Y$. Item 1 gives $L\cap U=X$, and item 2 then gives $L\setminus U=Y$. Hence $L=M$, and $M$ is stable.

## Depends on

- [Splitting sets](splitting-set-of-a-ground-normal-program.md)
- [Residual top program](residual-program-above-a-splitting-set.md)
- [Stable models of a normal logic program](../../../TheoryOfComputation/np-hard-problems-beyond-graphs/constraint-satisfaction-and-logic-problems/stable-model-existence/is-stable-model.md)
- [Normal logic program](normal-logic-program.md)

## Proof depends on

- [Gelfond–Lifschitz reduct](../../../TheoryOfComputation/np-hard-problems-beyond-graphs/constraint-satisfaction-and-logic-problems/stable-model-existence/reduct.md)
- [Least Herbrand model of a definite logic program](../../../ComputerScience/programming-languages/synchronous-and-logic-programming/effects-modules-and-logic-programming/part-03/least-herbrand-model-of-a-definite-logic-program.md)

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Section 3.4 (splitting sets, the base $b_U$ and the partial evaluation $e_U$ for programs with negation as failure) and Proposition 3.10 (the splitting theorem for answer sets; for programs without classical negation every set of atoms is consistent, and answer sets are the stable models of Gelfond and Lifschitz, as the bibliographical notes say); the bibliographical notes credit the splitting discussion to Lifschitz and Turner (1994).
- V. Lifschitz and H. Turner, "Splitting a logic program", in *Logic Programming: Proceedings of the Eleventh International Conference (ICLP 1994)*, MIT Press, 1994, author copy <https://www.cs.utexas.edu/~ai-lab/pubs/splitting.pdf>, Section 3: splitting sets, bottom, $e_U$ and solutions, and the Splitting Set Theorem (p. 5), for disjunctive programs with classical negation. Only an outline of the proof is given (p. 6); the proof above is written for finite ground normal programs.
