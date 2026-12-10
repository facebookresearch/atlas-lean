# AM ∩ coAM bound for avoiding hitting set generators

This page asks how powerful honest randomized polynomial-time non-adaptive reductions to avoiding the range of a computable hitting set generator can be, when the seed length of the generator is only slightly less than its output length.

A hitting set generator with seed length $s(n)<n$ is a computable family of functions $G_n$ from $s(n)$ bits to $n$ bits whose range hits every dense set that is computable by polynomial-size circuits. Seed length $n-\omega(\log n)$ means $s(n)=n-g(n)$, where $g(n)/\log n$ tends to infinity. An oracle avoids the range of $G$ if it accepts no output of any $G_n$ and accepts a dense set of strings of each length $n$. A reduction to avoiding the range must be correct with every such oracle.

A randomized polynomial-time reduction from a language $L$ is a probabilistic oracle machine that, on input $x$, runs in time polynomial in $|x|$ and outputs whether $x\in L$. For every input and every allowed oracle, it must be correct with probability greater than $1/2$. It is non-adaptive if all its queries are fixed by $x$ and its random bits before any answer is seen. It is polynomially honest if every query on input $x$ has length $|x|^{\Omega(1)}$. A language is computable if some Turing machine decides it. $\mathsf{AM}$ is the class of languages that have constant-round polynomial-time Arthur–Merlin protocols for membership, and $\mathsf{coAM}$ is the class of complements of languages in $\mathsf{AM}$.

**Theorem.** If a computable $L$ has a polynomially honest randomized polynomial-time non-adaptive reduction to avoiding the range of a computable hitting set generator with seed length $n-\omega(\log n)$, then $L\in\mathsf{AM}\cap\mathsf{coAM}$.

## Expansion

This result holds because a Kolmogorov oracle avoids the range of any computable hitting set generator.

## Depends on

- [The class AM (Arthur–Merlin)](../../complexity-classes/time-and-space-complexity-classes/am.md)
- [The class coAM](../../complexity-classes/time-and-space-complexity-classes/co-am.md)

## Proof depends on

- [Kolmogorov complexity](../k.md)
- [AM ∩ coAM bound for ω(log n)-approximating K](am-coam-bound-for-log-n-approximating-k.md)

## Sources

- Michael Saks and Rahul Santhanam, "On Randomized Reductions to the Random Strings", *37th Computational Complexity Conference (CCC 2022)*, LIPIcs, 2022, https://doi.org/10.4230/LIPIcs.CCC.2022.29 (Corollary 4).
