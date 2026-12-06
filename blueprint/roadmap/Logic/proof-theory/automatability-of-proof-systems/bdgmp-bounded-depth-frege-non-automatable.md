# Bonet–Domingo–Gavaldà–Maciel–Pitassi: bounded-depth Frege lacks feasible interpolation under exponential Diffie–Hellman hardness

**Theorem.** Suppose there is a constant $\varepsilon > 0$ such that the Diffie–Hellman function on inputs of $n$ bits cannot be computed by circuits of size less than $2^{n^{\varepsilon}}$. The Diffie–Hellman function computes the secret key $g^{ab} \bmod P$ from $P$, $g$, $g^a \bmod P$ and $g^b \bmod P$. Then bounded-depth Frege does not admit [feasible interpolation](feasible-interpolation.md). Here bounded-depth Frege is $\mathrm{AC}^0$-Frege: proofs of size polynomial in the proved formula in which every formula has depth at most a fixed constant.

**Consequence.** Under the same assumption, bounded-depth Frege is not automatable, provided it is closed under restrictions as in [the restriction argument](automatability-implies-interpolation.md).

## Proof sketch

The Diffie–Hellman formulas $DH_m$ of Bonet, Pitassi and Raz have $m$ variables, size polynomial in $m$, and $\mathrm{TC}^0$-Frege refutations of size polynomial in $m$. Take $m = (\log n)^k$ with $k > 1/\varepsilon$. Then every threshold and parity connective in these refutations has fan-in polylogarithmic in $n$. A $\mathrm{TC}^0$-Frege proof of size polynomial in $n$ with such connectives translates into an $\mathrm{AC}^0$-Frege proof of size polynomial in $n$ of any $\mathrm{AC}^0$ translation of the formula.

An $\mathrm{AC}^0$ translation has the same interpolation function as $DH_m$. So feasible interpolation for $\mathrm{AC}^0$-Frege would compute the Diffie–Hellman function on $(\log n)^k$ bits with circuits of size polynomial in $n$, that is, of size $2^{O(m^{1/k})}$, which is below $2^{m^{\varepsilon}}$. An automatable system that is closed under restrictions has feasible interpolation, which gives the consequence.

## Expansion

- *Strength of the hypothesis.* The hypothesis concerns circuits, so it is nonuniform. It is stronger than the polynomial-size hardness assumed by Bonet, Pitassi and Raz for $\mathrm{TC}^0$-Frege.
- *Other systems.* The source also notes that every system that p-simulates bounded-depth Frege, such as Frege or extended Frege, then lacks feasible interpolation.
- *Source statement.* The source states non-automatizability as a corollary. The closure under restrictions isolated above is the step used in the argument that relates the two properties.

## Depends on

- [Feasible interpolation](feasible-interpolation.md)
- [Bounded-depth Frege proofs](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Automatable proof systems](automatable-proof-system.md)

## Proof depends on

- Polynomial-size threshold-Frege refutations of the split Diffie–Hellman formulas $DH_m$ (Bonet–Pitassi–Raz, §§4–6). The [factoring lower bound](bpr-frege-non-automatable.md) is another use of those refutations, not itself a premise.
- [TC$^0$-Frege (threshold logic)](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)
- [Automatability implies feasible interpolation for systems closed under restriction](automatability-implies-interpolation.md)

## Sources

- M. L. Bonet, C. Domingo, R. Gavaldà, A. Maciel, T. Pitassi, "Non-automatizability of bounded-depth Frege proofs", Computational Complexity 13 (2004) 47-68, doi:10.1007/s00037-004-0183-5:
  - abstract, and Section 1, pp. 49–50: the hypothesis and systems that p-simulate bounded-depth Frege;
  - Definitions 3.2 and 3.3, p. 54: $\mathrm{TC}^0$-Frege and $\mathrm{AC}^0$-Frege proof families;
  - Theorem 6.1, p. 59: the translation for polylogarithmic fan-in;
  - Theorem 7.1 and its proof, p. 65.
- M. L. Bonet, T. Pitassi, R. Raz, "On interpolation and automatization for Frege systems", SIAM Journal on Computing 29(6) (2000) 1939-1967, doi:10.1137/S0097539798353230. Theorem 1.1, p. 1941: a proof system without feasible interpolation is not automatizable.
