# Inverting a random function on a uniform target

Draw a length-preserving function $f$ on finite bitstrings by choosing each $f(x)$ independently and uniformly among strings of length $|x|$. With probability one over $f$, for every probabilistic polynomial-time oracle Turing machine $T$ there is a polynomial $p$ such that for every input length $n$,

$$\Pr_{Y,r}\bigl[f(T^f(Y;r))=Y\bigr]\le p(n)/2^n.$$

Here $T$ has forward access to $f$, $Y$ is uniform on the $n$-bit strings, and $r$ is the machine’s independent random tape. The probability inside the bound holds $f$ fixed. The target is drawn uniformly, not by applying $f$ to a uniform input.

## Depends on

- [Probabilistic polynomial-time Turing machines](../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [The law of the random tape](../../../security-games/asymptotic-security/tape-law.md)
- [Adaptive oracle algorithms](../../../security-games/oracle-algorithms/oracle-comp.md)
- [Uniform distribution on a finite type](../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Evaluation of an oracle machine with adaptive queries](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/eval-oracle.md)

## Proof depends on

- [Markov's inequality](../../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [First Borel–Cantelli lemma for outer measures](../../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Sources

- S. Rudich, [*Limits on the Provable Consequences of One-way Functions*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1988/Archive/CSD-88-468.pdf), PhD dissertation, University of California, Berkeley, 1988, §6.1 (p. 10) for the distribution and access to the function; §6.2, Lemmas 6.1–6.3 and Theorem 6.1 (pp. 10–12), including the inversion experiment just before Lemma 6.3.
