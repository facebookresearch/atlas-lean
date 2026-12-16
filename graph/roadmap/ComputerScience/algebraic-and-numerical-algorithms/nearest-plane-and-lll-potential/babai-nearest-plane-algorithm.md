# Babai's nearest-plane algorithm

Given an ordered family of vectors in a real inner product space and a target, **Babai's nearest-plane algorithm** subtracts, from the last vector to the first, the integer multiple of each vector given by rounding against its unnormalized Gram–Schmidt vector, and outputs the target minus the final residual.

Let $E$ be a real inner product space, let $b_0, \dots, b_{n-1} \in E$ be an ordered family with unnormalized Gram–Schmidt vectors $v_0, \dots, v_{n-1}$, and let $t \in E$. Set $r = t$. For $j = n - 1, n - 2, \dots, 0$, let $c_j = \operatorname{round}\big(\langle r, v_j \rangle / \langle v_j, v_j \rangle\big)$, where half-integers round toward $+\infty$ and a zero Gram–Schmidt vector gives the quotient $0$, and replace $r$ by $r - c_j b_j$. The output is $t - r$.

## Context

The algorithm's guarantees are stated on [Nearest-plane guarantee](babai-nearest-plane-spec.md) and [Exact rational evaluation of nearest plane](babai-nearest-plane-eq-rat.md).

## Sources

- L. Babai, "On Lovász' lattice reduction and the nearest lattice point problem", *Combinatorica* 6(1) (1986), 1–13, <https://doi.org/10.1007/BF02579403>.
- O. Regev, "Lattices in Computer Science", Lecture 3, "CVP Algorithm", scribed by E. Kaplan, Tel Aviv University, Fall 2004, §1, step 2.
