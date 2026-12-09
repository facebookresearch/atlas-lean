# Encoding a Diophantine solution as a nonregular zero language

Fix an integer $k\ge 2$ and a polynomial $p\in\mathbb Z[X_1,\ldots,X_t]$. Choose an integer $r\ge 1$ with $K=k^r>t+2$ and set $a=t+1$, $b=t+2$. For $n\in\mathbb N_0$, write $z=(n)_K$ and put

$$
F(n)=p\bigl(|z|_1,\ldots,|z|_t\bigr)^2+\bigl(|z|_a-|z|_b\bigr)^2.
$$

This is an effectively $k$-regular sequence over $\mathbb Z$ with nonnegative values. Its zero language $\{(n)_k:F(n)=0\}$ is nonregular if and only if $p$ has a zero in $\mathbb N_0^t$. Standard digit words have no leading zeros, and zero has the empty word.

If there is no solution, the zero language is empty. For a solution $x$, form the fixed word $u=1^{x_1}\cdots t^{x_t}$, where the powers denote repetition of digits. In base $K$, intersect the zero language with $ua^+b^+$, then take the left quotient by $ua$. The result is exactly $\{a^{m-1}b^m:m\ge 1\}$: both squares vanish precisely when the polynomial vanishes and the two extra counts agree. This language is not regular: prefixing $a$ and adding the empty word gives the nonregular equal-block language. Intersection with a regular language and quotient by a fixed word preserve regularity.

A base-$k$ automaton for the zero language would also recognize it in base $K$: simulate it on the base-$k$ digits of the first nonzero base-$K$ digit without padding, then on blocks of exactly $r$ digits for the rest. Reject leading-zero words and handle the empty word separately. Thus nonregularity in base $K$ rules out such a base-$k$ automaton.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Digit counts in a canonical expansion](../../../../../NumberTheory/digits-numeration/digit-properties/irwin-series/digit-count.md)
- [Recognizability in base $k$](../../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-base-recognizable.md)

## Proof depends on

- [Polynomials in digit counts are effectively $k$-regular](digit-count-polynomials.md)
- [The product of recognizers recognizes the intersection](../../../../../TheoryOfComputation/regular-languages/syntactic-monoids/syntactic-monoids-and-boolean-operations/inter.md)
- [Regular languages are closed under left quotients by a word](../../../../../TheoryOfComputation/regular-languages/syntactic-monoids/language-quotients-and-syntactic-monoids/left-quotient-2.md)
- [Nonregularity of the equal-block language](../../../../../TheoryOfComputation/undecidable-problems/regularity-problem-for-context-free-languages/not-is-regular-zero-one.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §4.1, proof of Theorem H, equation (4.1) and the claim following it; §§1.2 and 1.5, Remark 1.1.
