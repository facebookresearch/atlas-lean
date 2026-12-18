# The canonical provability predicate for PA

Use first-order Peano arithmetic (PA) in Smith's Hilbert presentation, with classical logic and equality. Its nonlogical axioms are the universal closures of

$$
\begin{aligned}
0 &\ne Sx, & Sx=Sy &\to x=y,\\
x+0 &= x, & x+Sy &= S(x+y),\\
x\times 0 &= 0, & x\times Sy &= (x\times y)+x,
\end{aligned}
$$

and of the induction instances

$$
\bigl(F(0)\land \forall x\,(F(x)\to F(Sx))\bigr)\to \forall x\,F(x).
$$

Here $S$ denotes successor, $x,y$ are variables and $F(x)$ is any arithmetic formula with $x$ free and any number of additional free parameters, including none. Write $\mathrm{PA}\vdash A$ when there is a proof of the sentence $A$ in this calculus. A proof is a nonempty list of formulas, ending in $A$. Each line is a logical or arithmetic axiom, a formula $C$ inferred from earlier lines $B$ and $B\to C$, or a universal generalization of an earlier formula.

The agreement with [Provability in Peano arithmetic](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/paprovable.md) is on provable sentences, not on proof codes. The proof checker here uses Hilbert proofs and does not count the predecessor axiom Q7 as a separate axiom (Smith, §13.2, p. 91 on the redundancy of Q7, p. 92 on the choice of calculus).

Expand abbreviations before coding. For $i=0,1,\ldots$, variable $v_i$ has code $2(i+1)$. Assign the odd numbers from $1$ to $27$ in order to the symbols

$$
\neg,\quad\land,\quad\lor,\quad\to,\quad\leftrightarrow,\quad
\forall,\quad\exists,\quad =,\quad ( ,\quad ) ,\quad 0,\quad S,\quad +,\quad\times.
$$

The code $g(A)$ of a formula $A$ is the product of successive primes starting at $2$, with the successive symbol codes as exponents. Code a proof in the same way, now taking the formula codes as exponents. Write $\overline n$ for the numeral $S^n0$ for a natural number $n$.

Let $\mathrm{Prf}(v,x)$ be the canonical arithmetic formula for the test that $v$ codes a PA proof of the sentence with code $x$. A pair fails the test if either code is invalid. Use the $\Sigma_1$ formula built by translating the stages of the primitive recursive test of §20.4, including the line checks and the comparison of the last line's code with $x$. Canonical representation here requires this construction as well as numeralwise correctness: for each pair of natural numbers $m,n$, PA proves $\mathrm{Prf}(\overline m,\overline n)$ if the test succeeds and proves its negation otherwise.

The canonical provability predicate and its application to sentences are the abbreviations

$$
\mathrm{Prov}(x) := \exists v\,\mathrm{Prf}(v,x),\qquad
\Box A := \mathrm{Prov}(\overline{g(A)}).
$$

A primitive recursive test is one whose function returning $0$ for success and $1$ for failure is built from the zero function, successor and projections by composition and primitive recursion. In primitive recursion the initial value is given as a function of the parameters (a constant if there are none). A second given function computes each subsequent value from those parameters, the preceding index and the preceding value.

To define $\Sigma_1$, first form the smallest class containing comparisons $s=t$ and $s\leq t$ of terms and closed under propositional connectives and bounded quantification. Then close that class under conjunction, disjunction, bounded quantification and existential quantification. Here $s\leq t$ abbreviates $\exists z\,(z+s=t)$ with $z$ the first variable absent from both terms. In these formation rules a quantifier binds a variable free in its scope. A bounded quantifier restricts that variable to values at most a numeral or a different variable, using implication for a universal quantifier and conjunction for an existential one.

## Depends on

- [Language of arithmetic](../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md)
- [Numerals](../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Peano arithmetic](../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md): the theory, with the axiom presentation for coding specified above.
- [Every nonzero number is a successor (axiom Q7)](../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/q-axiom-seven.md): the predecessor axiom, numbered 3 in Smith's presentation of Robinson arithmetic.
- [Provability in Peano arithmetic](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/paprovable.md)
- [Arithmetization of syntax and the diagonal lemma](../../../Logic/proof-theory/arithmetization-of-syntax-and-the-diagonal-lemma.md): representation of the proof relation by an arithmetic formula correct on every pair of numerals.

## Sources

- Peter Smith, [*An Introduction to Gödel's Theorems*](https://logicmatters.net/igt/pdfs/GodelBookLM.pdf), second edition, Logic Matters corrected reprint, August 2020 ([author's download page](https://logicmatters.net/igt/)). For the logic and syntax: §13.2, pp. 91–92; §11.2, pp. 72–73; §§11.4–11.5, pp. 74 and 77. For coding and representation: §19.1, pp. 136–137 (basic symbol codes on p. 137, including $21$ for $0$); §19.3, p. 139; §20.4, pp. 149–151 (Theorem 20.7 on p. 151); §2.2, p. 9; §14.2, pp. 99–101; §14.6, p. 107; §5.5, pp. 43–44; §17.4, p. 129. For the predicate and notation: §24.1, p. 177; §31.1, pp. 233–234; §33.1, p. 245.
