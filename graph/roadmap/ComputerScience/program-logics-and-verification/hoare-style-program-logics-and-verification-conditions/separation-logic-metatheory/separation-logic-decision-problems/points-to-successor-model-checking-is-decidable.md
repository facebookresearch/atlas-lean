# Model checking for separation logic with points-to, zero and successor is decidable

There is a single algorithm that, given a formula $A$ of $\mathrm{SL}_{\mathbb N}$, a finite partial heap $h:\mathbb N\rightharpoonup\mathbb N$, and the values of an assignment $\sigma$ on the free variables of $A$, decides whether $\sigma,h\models A$ in the standard interpretation. The algorithm accepts the heap as a finite list of address-value pairs with distinct addresses. For a sentence, the assignment input is empty. The heap may also be empty, and quantifiers still range over all of $\mathbb N$.

## Proof sketch

For the fixed heap $h$, a points-to atom can be eliminated by enumerating the graph of $h$. For each natural number $k$, let $\bar k$ denote the term obtained by applying successor $k$ times to zero. If $\operatorname{dom}(h)$ denotes the domain of $h$, replace $t_1\hookrightarrow t_2$ by

$$
\bigvee_{a\in\operatorname{dom}(h)}\bigl(t_1=\bar a\land t_2=\overline{h(a)}\bigr).
$$

Use false, for example $\neg(0=0)$, for the empty disjunction. The replacement is equivalent at the fixed heap for every assignment, so replacing every occurrence, including under quantifiers, preserves truth. This is a direct way to perform the finite-heap elimination behind Proposition 7.8. After substituting numerals for the given free-variable values, the result is a sentence of successor arithmetic. It is decidable by Presburger arithmetic, interpreting successor as addition of one.

## Depends on

- [Separation logic with points-to, zero and successor](points-to-zero-successor-fragment.md)

## Proof depends on

- Decidability of first-order successor arithmetic on the natural numbers, as a fragment of Presburger arithmetic.

## Sources

- Sohei Ito and Makoto Tatsuta, *Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic*, Logical Methods in Computer Science 22(2), Article 22, 2026, <https://doi.org/10.46298/lmcs-22(2:22)2026>. Definition 7.2 and Proposition 7.8 give model checking and its decidability; Section 7 gives the reduction to successor arithmetic, and Proposition 7.9 records the restriction to the free variables.
