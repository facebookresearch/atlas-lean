# Termination on integer inputs for a linear loop with polynomial guards

Fix a comparison $s$, either $>$ or $\ge$. A loop has a rational $N\times N$ matrix $A$ and a list $P_1,\ldots,P_m$ of polynomials in $\mathbb Q[X_1,\ldots,X_N]$, with $N,m\ge 1$. There is no degree bound. The guard tests all $m$ comparisons $P_i(X)\mathrel{s}0$ before each simultaneous update $X:=AX$. If any comparison fails, the loop stops.

Let $T_s$ be the predicate that the loop terminates on **every** integer input. Equivalently,

$$
\forall x\in\mathbb Z^N\quad \exists k\in\mathbb N\quad \exists i\in\{1,\ldots,m\}\quad
\neg\bigl(P_i(A^k x)\mathrel{s}0\bigr).
$$

Here $k=0$ tests the initial state, and all iterates are evaluated in $\mathbb Q^N$ without rounding. The input to the decision problem is the loop, not $x$.

**Code convention.** Represent the loop by the nested pair $(N,(B,G))$. The list $B$ gives the $N^2$ matrix entries in row order. The nonempty list $G$ gives the polynomials in order. A polynomial is a list of terms $(e,q)$ with $e$ a list of $N$ natural exponents and $q$ a rational coefficient. Sum the terms $q\prod_{j=1}^N X_j^{e_j}$, allowing repeated exponents and the empty sum. Each rational, including a matrix entry, is a pair of an integer numerator and a positive natural denominator.

Use natural-number codes in binary, least significant bit first, without padding and with the empty word for zero. Naturals code themselves; $a$ and $-a-1$ for $a\in\mathbb N$ have integer codes $2a$ and $2a+1$. Pair codes $a,b$ by $\langle a,b\rangle=b^2+a$ if $a<b$, and $a^2+a+b$ otherwise. The empty list has code $0$; a head of code $a$ followed by a tail of code $b$ gives $1+\langle a,b\rangle$. On a natural number that does not encode a valid loop, $T_s$ is false.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Binary encoding, least significant bit first](../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/encode-nat-eq-cons.md)

## Proof depends on

None.

## Sources

- Bican Xia and Zhihai Zhang, [*Termination of Linear Programs with Nonlinear Constraints*](https://arxiv.org/pdf/0904.3588v1), arXiv:0904.3588v1 (2009), §1, loop $P_1$, and §2, Definition 1, loop $P'_1$ and the proof of Lemma 1, pp. 2–3, for the two guards, input domain and rational iteration. Journal version: [*Journal of Symbolic Computation* 45(11) (2010), 1234–1249](https://doi.org/10.1016/j.jsc.2010.06.006) (not read; unverified).
- The binary representation here fixes a convention, not a choice specified by Xia and Zhang. See Bjorn Poonen, [*Undecidable problems: a sampler*](https://arxiv.org/pdf/1204.0299v2), arXiv:1204.0299v2 (2014), §2, Remark 2.2, p. 2, on effective encodings. The component codes are Mathlib v4.36.0's [integers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Nat.lean#L40-L54), [pairs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Pairing.lean#L37-L38) and [lists](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/List.lean#L44-L46).
