# Reciprocal sums of integer sets

Some infinite sets of positive integers have a finite sum of reciprocals,
even when it is difficult to count their members. This topic collects such
convergence theorems and explicit bounds. Set sums count each integer once;
pair-indexed sums are identified explicitly. None of the prime-pattern
convergence statements assumes that the pattern occurs infinitely often.

## Prime and pseudoprime sets

- [Even base-2 pseudoprimes: convergence and explicit bounds](../../primes-primality/primality-tests-pseudoprimes/even-pseudoprimes/even-pseudoprime-reciprocal-sum-bounds.md).
- [Odd base-2 Fermat pseudoprimes](odd-pseudoprime-reciprocal-sum.md), with reciprocal sum less than $33$.
- [Carmichael numbers](carmichael-reciprocal-sum.md), with reciprocal sum less than $28$.
- [Twin primes: Brun's convergence theorem](../../distribution-of-primes/prime-patterns/brun-s-theorem/brun-twin-prime-reciprocal-series-summab.md), using the pair-indexed sum $1/p+1/(p+2)$.
- [An explicit upper bound for Brun's constant](../../distribution-of-primes/prime-patterns/brun-s-theorem/brun-constant-upper-bound.md).
- [Prime pairs with any fixed positive even gap](fixed-gap-prime-reciprocal-sum.md), not necessarily consecutive primes.
- [Sophie Germain primes](sophie-germain-reciprocal-sum.md), and consequently safe primes.
- [Prime-indexed primes and, more generally, almost primes of almost-prime index](../../distribution-of-primes/sieve-methods/almost-primes-of-almost-prime-index/summable-inv-almost-prime-index-set.md). This includes $p_{p_n}$, primes of semiprime index, and semiprimes of prime index.

## Divisor conditions and perfect powers

- [Amicable numbers](amicable-reciprocal-sum.md), with reciprocal sum less than $215$.
- [Primitive nondeficient numbers](primitive-nondeficient-reciprocal-sum.md), including all perfect numbers, even or odd.
- [Primitive pseudoperfect numbers](../../arithmetic-functions/perfect-numbers/pseudoperfect-numbers/conjecture-holds.md), Erdős Problem 469.
- [Powerful numbers](powerful-reciprocal-sum.md), with an exact zeta quotient.
- [Perfect powers](goldbach-euler-perfect-powers.md): the Goldbach–Euler identity for shifted reciprocals, and convergence of the unshifted reciprocal sum.

## Digit and additive restrictions

- [Integers avoiding a fixed decimal digit block](kempner-omitted-block.md), such as all integers with no digit $9$.
- [Palindromes in any fixed base](palindrome-reciprocal-sum.md).
- [Sets with no nontrivial three-term arithmetic progression](three-term-ap-free-reciprocal-sum.md).
- [Irwin sums for a prescribed digit count](../../digits-numeration/digit-properties/irwin-series/irwin-sum.md).

## Scope and background

The links outside this directory reuse canonical Atlas result pages. The new
pages are deferred targets with sources and expansion prerequisites, not new
Lean declarations or proofs.

Zero natural density alone does not imply convergence: the
[reciprocal sum of all primes diverges](../../distribution-of-primes/prime-number-theorem/mertens-theorems/dusart-reciprocal-prime-sum.md).
The unweighted sum $\sum 1/n$ is also different from the weight $1/(n\log n)$
used for [primitive sets](../primitive-sets/conjecture-holds.md).

- [Harmonic sum of a set up to a bound](../reciprocal-lcm-sums-of-integer-sets/recip-sum-up-to.md)
- [Natural density](../natural-and-logarithmic-density/has-density.md)
