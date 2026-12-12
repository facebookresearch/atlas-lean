# Clause normalization on failure derivations

The normal-form step in the conversion from clauses to a monotone circuit concerns a checker decomposition with inputs $X$, auxiliaries $Y$ and output $z$. Describe the transformation to clauses used to derive $\neg z$: eliminate negative input literals, orient the auxiliaries on failing inputs, and identify which clauses can be discarded. The form needed by the circuit construction has exactly one negative literal in each retained clause and that literal is not an input.

## Depends on

- [CNF decompositions of propagators and consistency checkers](../cnf-decomposition-of-a-propagator.md)

## Proof depends on

- [Removing negative input literals from a checker](positive-input-clauses.md)
- [Auxiliary polarities on false-only failure inputs](auxiliary-polarities.md)

## Construction to account for

Corollary 2 flips the polarity of auxiliaries forced true on failing inputs. The proof of Corollary 3 then ignores clauses that cannot become unit. An expansion should distinguish renaming a variable throughout the formula from omitting a clause, and specify preservation of the output test on every domain representation.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §4, Lemmas 2–3 and Corollaries 2–3 with their proofs, p. 416.
