# Encoding a Diophantine solution as a nonregular zero language

Fix integers $k\ge 2$ and $t\ge 1$, and let $p\in\mathbb Z[X_1,\ldots,X_t]$. Choose an integer $r\ge 1$ with $K=k^r>t+2$ and set $a=t+1$, $b=t+2$. For $n\in\mathbb N_0$, write $z=(n)_K$, let $|z|_d$ count the occurrences of digit $d$, and put

$$
F(n)=p\bigl(|z|_1,\ldots,|z|_t\bigr)^2+\bigl(|z|_a-|z|_b\bigr)^2.
$$

This is an effectively $k$-regular sequence over $\mathbb Z$ with nonnegative values. Its zero language $\{(n)_k:F(n)=0\}$ is nonregular if and only if $p$ has a zero in $\mathbb N_0^t$. Standard digit words have no leading zeros, and zero has the empty word.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Digit counts in a canonical expansion](../../../../../NumberTheory/digits-numeration/digit-properties/irwin-series/digit-count.md)
- [Recognizability in base $k$](../../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-base-recognizable.md)

## Proof depends on

- [Polynomials in digit counts are regular sequences](../digit-count-polynomials.md)
- [Passing from a power of the base to the base](../power-base-descent.md)
- [The product of recognizers recognizes the intersection](../../../../../TheoryOfComputation/regular-languages/syntactic-monoids/syntactic-monoids-and-boolean-operations/inter.md)
- [Regular languages are closed under left quotients by a word](../../../../../TheoryOfComputation/regular-languages/syntactic-monoids/language-quotients-and-syntactic-monoids/left-quotient-2.md)
- [Nonregularity of the equal-block language](../../../../../TheoryOfComputation/undecidable-problems/regularity-problem-for-context-free-languages/not-is-regular-zero-one.md)

## Remarks

Krenn and Shallit's proof (§4.1, Theorem H), paraphrased: both squares in (4.1) must vanish. Without a solution the zero language is empty. Given a solution $x$, write $u=1^{x_1}\cdots t^{x_t}$. Intersect the base-$K$ zero language with $ua^+b^+$, then take the left quotient by the word $ua$. The prefix $u$ fixes the polynomial's arguments, and the second square forces equal numbers of $a$ and $b$. The quotient is exactly $\{a^{m-1}b^m:m\ge 1\}$. Intersection with a regular language and left quotient by a fixed word preserve regularity, but this quotient is nonregular; the authors cite [7, Examples 2.8 and 5.2].

## Expansion

Equal blocks (derived, not stated in the source): prefixing $a$ to every word of the quotient and adding the empty word gives $\{a^mb^m:m\ge 0\}$. If the quotient were regular, these operations would make the equal-block language regular as well.

Change of base (derived, not stated in the source): a base-$k$ automaton could read a canonical base-$K$ word by simulating its first digit in base $k$ without padding, then simulating each remaining digit as a block of exactly $r$ base-$k$ digits. Reject a leading zero and treat the empty word separately. This would recognize the base-$K$ zero language, so its nonregularity rules out a base-$k$ automaton.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v2](https://arxiv.org/abs/2005.09507v2), §4.1, proof of Theorem H, equation (4.1) and its claim; §§1.2 and 1.5, Remark 1.1.
