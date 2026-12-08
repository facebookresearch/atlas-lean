# Krajíček–Pudlák: extended Frege has no feasible interpolation if RSA is secure

**Theorem.** If the RSA cryptosystem is secure against adversaries computing functions in $\mathsf{P/poly}$, then there exists a family of split sequents with polynomial-size extended Frege proofs for which no family of polynomial-size circuits computes interpolation functions. The conclusion concerns this hard family, not every sequent with a short proof. In particular, extended Frege does not admit [feasible interpolation](feasible-interpolation.md).

## Proof sketch

From RSA, Krajíček and Pudlák define a pair of disjoint $\mathsf{NP}$ sets $A_0, A_1$ by $\Sigma^b_1$-formulas. The shared parameters are the public key and the ciphertext, and the witnesses are private. Disjointness is provable in $S^1_2$, while no set in $\mathsf{P/poly}$ separates the two sets if RSA is secure against adversaries computing functions in $\mathsf{P/poly}$.

The disjointness is a $\Pi^b_1$ statement provable in $S^1_2$, so its propositional translations have polynomial-size extended Frege proofs. An interpolation circuit for these sequents would separate $A_0$ from $A_1$.

## Expansion

- *Disjoint-pair lemma.* Expand Theorem 1 of Krajíček and Pudlák as a separate proof prerequisite: give the two $\Sigma^b_1$ definitions, the $S^1_2$ proof of their disjointness, and the conditional absence of a $\mathsf{P/poly}$ separator.
- *Automatability.* Combined with [the restriction argument](automatability-implies-interpolation.md), the theorem shows that extended Frege is not automatable under the same assumption, provided it is closed under restrictions in the sense used there. That argument is due to Impagliazzo and appears as Theorem 1.1 of Bonet, Pitassi and Raz. Krajíček and Pudlák state the interpolation result.
- *Uniformity.* The hypothesis concerns $\mathsf{P/poly}$, so it is nonuniform.
- *Another hypothesis.* Bonet, Pitassi and Raz reach the same conclusion for extended Frege from the hardness of factoring Blum integers, through [their result](bpr-frege-non-automatable.md) for systems that p-simulate $\mathrm{TC}^0$-Frege.

## Depends on

- [Feasible interpolation](feasible-interpolation.md)
- [Extended Frege proof systems](../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/extended-frege-system.md)

## Proof depends on

- Theorem 1 of Krajíček and Pudlák: a pair of disjoint $\mathsf{NP}$ sets, given by $\Sigma^b_1$ formulas, whose disjointness is provable in $S^1_2$ and which have no $\mathsf{P/poly}$ separator under the stated RSA security assumption. This is a distinct prerequisite with no page here.
- [Cook's translation of $S^1_2$-proofs into extended Frege proofs](../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/cook-translation-of-s21-into-extended-frege.md)

## Sources

- J. Krajíček, P. Pudlák, "Some consequences of cryptographical conjectures for S^1_2 and EF", Information and Computation 140(1) (1998) 82-94, doi:10.1006/inco.1997.2674. Numbering in the [authors’ revised PostScript copy](https://www.karlin.mff.cuni.cz/~krajicek/j-crypto.ps):
  - abstract;
  - Theorem 1: the disjoint pair, and that disjointness is provable in $S^1_2$;
  - Section 3, Corollary 10: if RSA is secure against an adversary computing functions in $\mathsf{P/poly}$, some sequence of sequents has polynomial-size $EF$-proofs but no polynomial-size interpolation circuits.
- M. L. Bonet, T. Pitassi, R. Raz, "On interpolation and automatization for Frege systems", SIAM Journal on Computing 29(6) (2000) 1939-1967, doi:10.1137/S0097539798353230. Theorem 1.1, p. 1941: a proof system without feasible interpolation is not automatizable.
