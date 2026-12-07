# Finite thickening is negligible along a right Følner sequence

Let $(F_n)$ be a [right Følner sequence](right-folner-sequences.md) in a countable group $G$, and let $S\subseteq G$ be finite. Then

$$
\lim_{n\to\infty}\frac{|F_nS\setminus F_n|}{|F_n|}=0,
\qquad F_nS=\{fs:f\in F_n,\ s\in S\}.
$$

No symmetry or identity-element assumption on $S$ is needed.

## Proof sketch

The set $F_nS\setminus F_n$ is the union over $s\in S$ of $F_ns\setminus F_n$. Its size divided by $|F_n|$ is at most the sum of the corresponding ratios. Each term tends to zero, and the sum is finite. This also covers $S=\varnothing$.

## Expansion

Statement prerequisites:

- [Right Følner sequences](right-folner-sequences.md)

Proof prerequisites:

None beyond finite union bounds and the definition of convergence.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Lemma 5.11 and its proof.
