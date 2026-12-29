# Effective inputs for the Downward Algebra and SPARQL

The inputs to the source problems are finite expressions over one binary relation
symbol. The target problems take finite patterns in a specified filter fragment,
not RDF graphs. In particular the names of variables, IRIs and literals in the
pattern are part of the input. The abstract sets of terms used to describe a
solution are not themselves machine inputs. The reductions require effective
presentations of these grammars: a machine must be able to inspect and construct
syntax, compare names, and choose a variable outside any given finite set. The
coding condition below concerns the codes themselves, not these operations.

For the multi-stack machine formulation, the coding data for each input type $X$
are a map $E:X\to\mathbb N$ and a decoder $D$ on natural numbers returning either
an element of $X$ or failure. Decoding $E(x)$ must return $x$. The function on
natural numbers returning $0$ on failure of $D$ and $1+E(x)$ when $D$ returns $x$
must be primitive recursive.

Write $E_{\mathrm{DA}}$ and $E_{\mathrm{SPARQL}}$ for the source and target encoders.
A multi-stack machine implementing a translation $f$ must compute a total
function on natural numbers, written in binary, that takes $E_{\mathrm{DA}}(e)$
to $E_{\mathrm{SPARQL}}(f(e))$ for every expression $e$.

## Depends on

- [The one-symbol Downward Algebra](downward-algebra.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Expansion

Specify the codes for both grammars, including an effective vocabulary for
pattern inputs. Link the decoding checks, computable syntax constructors and
case analysis, and the operations on names needed for renaming and choosing
fresh variables. Use the same pattern codes for the reductions and the decision
problems.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §§2.1–2.2 and 2.4, pp. 405–407, and §4, pp. 412–417 (input grammars and translations, not a choice of machine codes).
- Mathlib, [encodings, decoders and the round trip](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Encodable/Basic.lean#L50-L56), [coding a decoding result](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Encodable/Basic.lean#L145-L156) and [primitive recursive coding](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L131-L132).
