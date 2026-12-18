# While programs compute partial recursive store maps

Let $A$ be a finite program built from empty commands, assignments, sequential composition, two-branch conditionals, and while loops. Assignment expressions are $\mathcal{N}$-terms and guards are quantifier-free $\mathcal{N}$-formulas, evaluated in the standard interpretation on $\mathbb{Z}$. Let $x_1,\ldots,x_n$ be a list of distinct variables containing every variable of $A$, where $n\ge 0$. A store is the tuple of their integer values, in the listed order. An empty command leaves the store unchanged. An assignment evaluates its term in the current store, stores the resulting integer in its destination, and leaves every other coordinate unchanged. Sequential composition runs the second command on the final store of the first, and diverges if either command so reached diverges. A conditional runs its then branch if the guard is true in the current store and its else branch otherwise. A while loop tests its guard in the current store; if false it returns that store, and if true it executes the body and repeats the test from the resulting store. It diverges if a body execution diverges or if the guard never becomes false. The partial map from initial to final stores is partial recursive: there exists a deterministic Turing machine that, for every store $(a_1,\ldots,a_n)\in\mathbb{Z}^n$, halts on its encoding if and only if $A$ terminates from that store, and upon halting outputs the encoding of the final store. For this encoding, each integer is written as a sign ($+$ for nonnegative and $-$ for negative) followed by the binary digits of its absolute value, with no leading zeros except for the single digit for zero. Tuple entries are separated by commas and enclosed in square brackets; for $n=0$, the unique store is encoded by the bracket pair with nothing between the brackets.

## Depends on

- [First-order arithmetic as an assertion language](../hoare-logic/first-order-arithmetic-as-an-assertion-language.md)

## Proof depends on

None.

## Sources

- S. A. Cook, "Soundness and completeness of an axiom system for program verification", SIAM Journal on Computing 7(1):70–90 (1978), <http://www.cs.utoronto.ca/~sacook/homepage/soundness.pdf>, Sections 2–3, pp. 71–74, and Section 6, proof of Lemma 5, p. 86.
