# M3, ideal form: invertible ideals of a quadratic order up to scalars are products of primes of prime norm

**M3, ideal form: invertible ideals of a quadratic order up to scalars are products of
primes of prime norm.** Let $O$ be an order in a number field $K$ of degree
$[K : \mathbb{Q}] = 2$ (for instance an imaginary quadratic field), with conductor
$\mathfrak{c} = \{x \in \mathcal{O}_K : x\mathcal{O}_K \subseteq O\}$ (pulled back to $O$), and
let $M \geq 1$ be an integer. Then every invertible fractional ideal $I$ of $O$ is
$I = x\,\mathfrak{p}_1 \cdots \mathfrak{p}_r$ with $x \in K$, $x \neq 0$, and prime ideals
$\mathfrak{p}_i$ of $O$, each invertible as a fractional ideal, coprime to $\mathfrak{c}$
($\mathfrak{p}_i + \mathfrak{c} = O$), and of prime norm $\#(O/\mathfrak{p}_i) = p_i$ with
$p_i \nmid M$.

This is the elementary route to a weak form of A. V. Sutherland, *18.783 Elliptic Curves*, Fall
2025, Lecture 20, Theorem 20.11 (p. 6: "Every ideal class in cl(O) contains infinitely many ideals
of prime norm"), which Sutherland proves by citing Cox, *Primes of the form* $x^2 + ny^2$,
Theorems 7.7 and 9.12. Proof: by K. Conrad,
*The conductor ideal of an order*, Theorem 5.2(1) (p. 14;
`NumberField.IsOrder.exists_eq_spanSingleton_mul_of_ne_bot`), $I = x\mathfrak{b}$ with
$\mathfrak{b}$ an ideal of $O$ coprime to $M$ and to $\mathfrak{c}$; by Conrad, Theorem 3.6
(p. 6; `NumberField.IsOrder.prod_and_isUnit_of_sup_conductor_eq_top`), $\mathfrak{b}$ is a
product of invertible primes, each coprime to $M\mathfrak{c}$; a factor of norm not prime is
$pO$ (`NumberField.IsOrder.natCard_quotient_eq_or_eq_span_of_finrank_eq_two`) and is moved
into $x$. The instance `IsFractionRing O K` follows from `hO` and is assumed only to state the
identity with `FractionalIdeal.spanSingleton`.
