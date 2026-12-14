# Ordinary marked series of cycles

Let $H\in R[[t]]$, with $R=\mathbb Q[u_1,\ldots,u_d]$, be the ordinary marked series of a class with no size-zero objects. A cycle is a nonempty list modulo rotations, not reflections. Give it the sum of the component sizes and the coordinatewise sum of their marks. Its ordinary marked series is

$$\sum_{r\ge1}\frac{\varphi(r)}{r}\bigl[-\log(1-H_r)\bigr].$$

Here $H_r$ uses simultaneous size-and-mark power substitution, and $\varphi$ is Euler's totient function. For $Z\in tR[[t]]$, the operation $-\log(1-Z)$ means $\sum_{j\ge1}Z^j/j$, the negative of `PowerSeries.logOf` at $1-Z$.

## Depends on

- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Cycle construction for unlabelled classes](../ordinary-symbolic-method/cycle-construction.md)
- [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Weighted repetition identities for lists and cycles](weighted-repetition-identities.md)
- [Length division for primitive cycles and the length mark at one](weighted-length-division.md)
- [Ordinary marked series of sequences](marked-sequences.md)
- [Totient-weighted divisor sum identity](../../../necklaces-over-a-group-with-identity-product/sum-div-mul-eq-sum-totient-mul.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem III.1, pp. 165–166](https://ac.cs.princeton.edu/home/AC.pdf), whose cycle rule states the formula under the multi-index convention (19) of p. 165, which marks size and the parameters alike; see also [§I.2.1, p. 26 and Theorem I.1, p. 27](https://ac.cs.princeton.edu/home/AC.pdf) for the construction and its unmarked rule, and [Appendix A.4, Eq. (10) and its derivation, pp. 729–730](https://ac.cs.princeton.edu/home/AC.pdf) for the proof with one mark.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`PowerSeries.coeff_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L48-L61) and [`PowerSeries.logOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L94-L105).
