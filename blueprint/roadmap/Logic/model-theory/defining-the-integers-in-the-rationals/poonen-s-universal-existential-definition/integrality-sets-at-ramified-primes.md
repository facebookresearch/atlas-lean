# $T_{a,b}$ is the set of rationals integral at the primes ramified in $H_{a,b}$

Let $a, b \in \mathbb{Q}^\times$ with $a > 0$ or $b > 0$. Then

$$T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)},$$

where $\mathbb{Z}_{(p)}$ is the ring of rational numbers whose denominator in lowest terms is prime
to $p$, that is $\mathbb{Q} \cap \mathbb{Z}_p$, and the intersection over the empty set is
$\mathbb{Q}$.

This is Poonen's Lemma 2.5. His proof, with the finiteness of $\Delta_{a,b}$ made explicit: let
$T'_{a,b}$ be the right-hand side. Lemmas 2.1 and 2.2 give $S_{a,b} \subseteq T'_{a,b}$, so
$T_{a,b} \subseteq T'_{a,b}$, as $T'_{a,b}$ is a ring. Conversely, let $t \in T'_{a,b}$. The set
$\Delta_{a,b}$ is finite: at an odd prime $p$ at which $a$ and $b$ are $p$-adic units,
$(a, b)_p = 1$, so $p \notin \Delta_{a,b}$. Each $U_p$ is nonempty and satisfies $-U_p = U_p$
(replace $x$ by $-x$), so $0 \in U_p + U_p$; choose $n \in \{0, 1, \dots, N - 1\}$ with
$n \equiv t \pmod p$ for every prime $p \le 11$ in $\Delta_{a,b}$, so that
$\operatorname{red}_p(t - n) \in U_p + U_p$ for these $p$. For each $p > 11$, Lemma 2.3 gives
$\operatorname{red}_p(t - n) \in U_p + U_p$. By the Chinese remainder theorem there is $s \in \mathbb{Z}$
with $\operatorname{red}_p(s) \in U_p$ and $\operatorname{red}_p(t - n - s) \in U_p$ for all
$p \in \Delta_{a,b}$. Then $s$ and $t - n - s$ lie in $S_{a,b}(\mathbb{Q}_p)$ for every $p$, by
Lemma 2.1 (part 2 for $p \in \Delta_{a,b}$, part 1 otherwise), hence in $S_{a,b}$ by Lemma 2.2, and
$t = s + (t - n - s) + n \in T_{a,b}$.

## Depends on

- [The sets $T_{a,b}$](integrality-sets.md)
- [The ramified primes of the quaternion algebra $H_{a,b}$](../../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/quaternion-algebra-ramified-primes.md), for $\Delta_{a,b}$
- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers.md)

## Proof depends on

- [Reduced-trace sets over $\mathbb{Q}_p$](local-reduced-trace-sets.md), Lemma 2.1
- [Hasse principle for the reduced-trace sets](hasse-principle-for-reduced-trace-sets.md), Lemma 2.2
- [Every element of a finite field with more than 11 elements is a sum of two elements of $U_q$](../../../../FieldTheory/finite-fields/sums-of-two-irreducible-quadratic-traces.md), Lemma 2.3
- [Ramification of $H_{a,b}$ at a prime is detected by the Hilbert symbol](../../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/ramification-and-the-hilbert-symbol.md) and [the Hilbert symbol of two $p$-adic units is trivial for odd $p$](../../../../NumberTheory/p-adic-numbers/hilbert-symbol/hilbert-symbols-of-p-adic-integer-units/hilbert-symbol-units-eq-one-of-odd.md), for the finiteness of $\Delta_{a,b}$

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, Amer. J. Math. 131 (2009), no. 3, 675–682; author's version with the corrections of
  April 15, 2019 to the proof of Lemma 2.3, <https://math.mit.edu/~poonen/papers/ae.pdf>: Lemma 2.5
  and its proof, p. 3 (Lemma 2.4 in arXiv:math/0703907v1).
