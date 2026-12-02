# Polyregular functions are exactly the string-to-string MSO interpretations

Polyregular functions, the string functions computed by simple imperative programs with nested for-loops, are exactly the [string-to-string MSO interpretations](string-to-string-mso-interpretation.md); as a consequence these interpretations are closed under composition, although the obvious substitution argument fails for MSO.

A *for-program* over input alphabet $\Sigma$ and output alphabet $\Gamma$ uses position variables, each introduced by a loop `for x in first..last` or `for x in last..first` that runs over all input positions in increasing or decreasing order; conditionals testing the order of position variables and the labels at them; instructions that output a letter of $\Gamma$; and Boolean variables declared inside a loop scope and reinitialized to false at each iteration of that loop. Position variables cannot be assigned. A string function is *polyregular* if a for-program computes it, and *first-order polyregular* if a program does in which Boolean variables are only ever set from false to true.

**Theorem (Bojańczyk, Kiefer, Lhote).**

1. A string-to-string function is polyregular if and only if it is a string-to-string MSO interpretation.
2. It is first-order polyregular if and only if it is a string-to-string first-order interpretation.

**Corollary.** String-to-string MSO interpretations are closed under composition, and the inverse image of a regular language under one is regular.

The corollary is not obtained by substituting formulas: composing two interpretations of dimensions $k_1 \ge 2$ and $k_2$ would require quantifying over sets of $k_1$-tuples, which monadic logic cannot do. The proof goes through for-programs, whose closure under composition is known. Its key step shows that an MSO formula defining a linear order on $k$-tuples of positions of strings must implicitly order them lexicographically, a hidden stack discipline that a program with nested loops can follow. Every polyregular function has output size polynomial in its input size.

## Depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Expansion

Needs a definition page for for-programs and first-order for-programs. The proof needs: closure of for-programs under composition (proved in other work, cited by the source), the decomposition of polyregular functions into a letter-to-letter rational function followed by a first-order polyregular function (Lemma 9, proved in the full version), the domination lemmas (Lemmas 12 and 13) and the enumerator lemma (Lemma 11). Other models of polyregular functions (pebble transducers, functional programs, combinators) are equivalent according to the literature but their equivalence proofs are outside this page's settling sources.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 3, Definition 5 and Figure 1 (for-programs, first-order for-programs, polyregular functions); Section 4, Theorem 7 and Corollary 8 (the equivalences and closure under composition), with the introduction (closure under composition and regular inverse images as corollaries) and Section 2.1 (why substitution fails for MSO in dimension at least two).
