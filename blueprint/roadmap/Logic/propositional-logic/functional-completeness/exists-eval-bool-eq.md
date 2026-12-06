# Functional completeness

Every Boolean function of the atoms in a finite list is the
truth table, on valuations with `⊥` false, of some proposition.

## Remarks

Here $f$ takes a valuation of the entire atom type, not an arbitrarily indexed vector of independent inputs. The support hypothesis is that any two valuations agreeing on every entry of the list give the same value of $f$. Entries may repeat; an empty list forces $f$ to be constant. The conclusion realizes $f$ for every valuation that makes the distinguished atom $\bot$ false. It does not assert equality on all valuations or an exact syntactic support for the witness.

See [Shannon expansion](shannon.md), [Correctness of the expansion](eval-bool-shannon.md).

## Sources

- [`Cslib.Logic.LegacyPL.exists_evalBool_eq`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/FunctionalCompleteness.lean#L120-L123), the exact formal statement and proof.
- H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed. (2001), §1.5, Theorem 15B (realization of Boolean functions of positive arity). The formal construction also handles an empty support, with witnesses $\bot$ and $\bot\to\bot$.
