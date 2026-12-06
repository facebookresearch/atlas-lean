# Bonet–Pitassi–Raz: Frege and TC$^0$-Frege lack feasible interpolation unless Blum integers are easy to factor

A Blum integer is a product $p_1 p_2$ of primes with $p_1 \equiv p_2 \equiv 3 \pmod 4$.

**Theorem.** Unless the factoring of Blum integers is computable by polynomial-size circuits, neither Frege systems nor $\mathrm{TC}^0$-Frege admit [feasible interpolation](feasible-interpolation.md).

**Consequence.** Under the same assumption, a proof system that p-simulates $\mathrm{TC}^0$-Frege on the formulas below is not automatable, provided it is closed under restrictions as in [the restriction argument](automatability-implies-interpolation.md). Examples include $\mathrm{TC}^0$-Frege itself, Frege and extended Frege. Refutations and automatability are taken for formulas of each system's own language.

## Proof sketch

The formulas encode the Diffie–Hellman key exchange modulo a number $P$ as an unsatisfiable split formula $DH_n$:
- the shared variables hold the public data $P, g, X, Y$, together with auxiliary values that are computable from them, such as $g^{2^i} \bmod P$;
- the two parts assert that the least significant bit of the exchanged secret key is $0$, respectively $1$.

$\mathrm{TC}^0$-Frege proves the uniqueness of the key, and with it the unsatisfiability of $DH_n$, in polynomial size. This is because the needed arithmetic (iterated addition and multiplication, modular arithmetic and the Chinese remainder theorem) has polynomial-size $\mathrm{TC}^0$-Frege proofs.

An interpolation function computes that bit of the secret key from the public data, and the same holds for every other bit. So feasible interpolation would break the Diffie–Hellman scheme with polynomial-size circuits. For a Blum integer $P$, this would factor $P$, by a reduction of Biham, Boneh and Reingold. Frege p-simulates $\mathrm{TC}^0$-Frege on these formulas, so the same holds for Frege.

An automatable system that is closed under restrictions has feasible interpolation, which gives the consequence.

## Expansion

- *Uniformity.*
  - The hypothesis concerns circuits, so it is nonuniform. The conclusion about automatability concerns deterministic algorithms.
  - The formulas $DH_n$ are themselves nonuniform: they hardwire, for each length, small primes and constants used for iterated products. The source leaves the uniform setting open.
- *Source statement.* The source states the consequence for $\mathrm{TC}^0$-Frege "as well as any system that can polynomially simulate" it. Its proof that a system without feasible interpolation is not automatizable substitutes an assignment into a refutation. That is the closure under restrictions stated above.
- *Size.* Proof size counts symbols, summed over the sequents of a proof.

## Depends on

- [Feasible interpolation](feasible-interpolation.md)
- [Automatable proof systems](automatable-proof-system.md)
- [TC$^0$-Frege (threshold logic)](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)
- [Frege proof systems](../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)

## Proof depends on

- The polynomial-size threshold-Frege refutations of the split Diffie–Hellman formulas, including the shared auxiliary arithmetic data (source, §§4–6).
- [Automatability implies feasible interpolation for systems closed under restriction](automatability-implies-interpolation.md)
- Breaking the Diffie–Hellman scheme modulo a Blum integer is at least as hard as factoring it (Biham, Boneh and Reingold, 1999) (no page).

## Sources

- M. L. Bonet, T. Pitassi, R. Raz, "On interpolation and automatization for Frege systems", SIAM Journal on Computing 29(6) (2000) 1939-1967, doi:10.1137/S0097539798353230:
  - Section 1, pp. 1939–1940: feasible interpolation;
  - Theorem 1.1 and its proof, p. 1941: no feasible interpolation implies not automatizable;
  - Section 1.3, p. 1942: the main result for Frege and $\mathrm{TC}^0$-Frege, and Blum integers;
  - p. 1943: the Diffie–Hellman formulas and the reduction to factoring Blum integers;
  - Section 4, pp. 1948–1949: the formulas and their auxiliary shared variables;
  - Section 6, p. 1951: the consequence for systems that p-simulate $\mathrm{TC}^0$-Frege, and nonuniformity.
- E. Biham, D. Boneh, O. Reingold, "Breaking generalized Diffie–Hellman modulo a composite is no easier than factoring", Information Processing Letters 70 (1999) 83–87. Not opened.
