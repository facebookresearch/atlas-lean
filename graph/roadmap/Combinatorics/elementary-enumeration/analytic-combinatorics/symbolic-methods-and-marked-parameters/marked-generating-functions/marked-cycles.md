# Ordinary marked series of cycles

Let $H\in R[[t]]$, with $R=\mathbb Q[u_1,\ldots,u_d]$, be the ordinary marked series of a class with no size-zero objects. A cycle is a nonempty list modulo rotations, not reflections. Give it the sum of the component sizes and the coordinatewise sum of their marks. Its ordinary marked series is

$$\sum_{r\ge1}\frac{\varphi(r)}{r}\bigl[-\log(1-H_r)\bigr].$$

Here $H_r$ uses simultaneous size-and-mark power substitution, and $\varphi$ is Euler's totient function. For $Z\in tR[[t]]$, the operation $-\log(1-Z)$ means $\sum_{j\ge1}Z^j/j$, the negative of `PowerSeries.logOf` at $1-Z$.

## Expansion

Prerequisites for the weighted version of Flajolet–Sedgewick, Appendix A.4, pp. 729–730:

- Weighted list and cycle repetition identities, using the [unique primitive root of a word](https://github.com/facebookresearch/atlas-lean/blob/1ee9d39b38b745e434e2322439e2528fcabf6004/MathlibExt/Combinatorics/Words/PrimitiveRoot.lean#L143-L163).
- Möbius inversion for simultaneous size, mark and length scaling.
- Coefficientwise length division for primitive cycles and evaluation of the length mark at one.

## Depends on

- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Cycle construction for unlabelled classes](../ordinary-symbolic-method/cycle-construction.md)
- [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Ordinary marked series of sequences](marked-sequences.md)
- [Primitivity via distinct rotations](../../../../combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word-iff-nodup-cyclic-permu.md)
- [Möbius inversion formula for divisor sums](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Totient-weighted divisor sum identity](../../../necklaces-over-a-group-with-identity-product/sum-div-mul-eq-sum-totient-mul.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.1, p. 26, Theorem I.1, p. 27, and Theorem III.1, pp. 165–166](https://ac.cs.princeton.edu/home/AC.pdf); see also [Appendix A.4, Eq. (10) and its derivation, pp. 729–730](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`PowerSeries.coeff_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L48-L61) and [`PowerSeries.logOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L94-L105).
