# Bonet–Domingo–Gavaldà–Maciel–Pitassi: bounded-depth Frege lacks feasible interpolation under exponential Diffie–Hellman hardness

**Theorem.** Suppose there is a constant $\varepsilon > 0$ such that the Diffie–Hellman function on inputs of $n$ bits cannot be computed by circuits of size less than $2^{n^{\varepsilon}}$. The Diffie–Hellman function computes the secret key $g^{ab} \bmod P$ from $P$, $g$, $g^a \bmod P$ and $g^b \bmod P$. Then bounded-depth Frege does not admit [feasible interpolation](feasible-interpolation.md). Here bounded-depth Frege is $\mathrm{AC}^0$-Frege: proofs of size polynomial in the proved formula in which every formula has depth at most a fixed constant.

## Proof sketch

The Diffie–Hellman formulas $DH_m$ of Bonet, Pitassi and Raz have $m$ variables, size polynomial in $m$, and $\mathrm{TC}^0$-Frege refutations of size polynomial in $m$. Take $m = (\log n)^k$ with $k > 1/\varepsilon$. Then every threshold and parity connective in these refutations has fan-in polylogarithmic in $n$. A $\mathrm{TC}^0$-Frege proof of size polynomial in $n$ with such connectives translates into an $\mathrm{AC}^0$-Frege proof of size polynomial in $n$ of any $\mathrm{AC}^0$ translation of the formula.

An $\mathrm{AC}^0$ translation has the same interpolation function as $DH_m$. So feasible interpolation for $\mathrm{AC}^0$-Frege would compute the Diffie–Hellman function on $(\log n)^k$ bits with circuits of size polynomial in $n$, that is, of size $2^{O(m^{1/k})}$, which is below $2^{m^{\varepsilon}}$.

## Expansion

Give the two stages of the proof their own statements: the polynomial-size threshold-Frege refutations of $DH_m$ used in Theorem 7.1 (p. 65), and the bounded-depth translation for polylogarithmic fan-in (Theorem 6.1, p. 59). Specify the input length and the proof-size bound in each; the identification of $m$ with $(\log n)^k$ belongs to their application.

- *Automatability (a corollary).* Under the same Diffie–Hellman assumption, the source also concludes that bounded-depth Frege is not automatable. The [restriction argument](automatability-implies-interpolation.md) uses closure under substituting constants into a refutation; this is a step from the interpolation result, not a hypothesis of Theorem 7.1.
- *Strength of the hypothesis.* The hypothesis concerns circuits, so it is nonuniform. It is stronger than the polynomial-size hardness assumed by Bonet, Pitassi and Raz for $\mathrm{TC}^0$-Frege.
- *Other systems.* The source also notes that every system that p-simulates bounded-depth Frege, such as Frege or extended Frege, then lacks feasible interpolation.

## Depends on

- [Feasible interpolation](feasible-interpolation.md)
- [Bounded-depth Frege proofs](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Proof depends on

- Polynomial-size threshold-Frege refutations of the split Diffie–Hellman formulas $DH_m$ (Bonet–Pitassi–Raz, §§4–5 and 7 (proof of Lemma 5.1)).
- [TC$^0$-Frege (threshold logic)](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)

## Sources

- M. L. Bonet, C. Domingo, R. Gavaldà, A. Maciel, T. Pitassi, "Non-automatizability of bounded-depth Frege proofs", Computational Complexity 13 (2004) 47-68, doi:10.1007/s00037-004-0183-5:
  - abstract, and Section 1, pp. 49–50: the hypothesis and systems that p-simulate bounded-depth Frege;
  - Definitions 3.2 and 3.3, p. 54: $\mathrm{TC}^0$-Frege and $\mathrm{AC}^0$-Frege proof families;
  - Theorem 6.1, p. 59: the translation for polylogarithmic fan-in;
  - Theorem 7.1 and its proof, p. 65.
- M. L. Bonet, T. Pitassi, R. Raz, "On interpolation and automatization for Frege systems", SIAM Journal on Computing 29(6) (2000) 1939-1967, doi:10.1137/S0097539798353230. Theorem 1.1, p. 1941: a proof system without feasible interpolation is not automatizable.
