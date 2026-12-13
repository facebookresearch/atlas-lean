# Trace sets for finite-field elements of half the full multiplicative order

Let $q$ be an odd prime power, $n\ge 2$, $K=\mathbb F_q$ and $E=\mathbb F_{q^n}$. Call $\xi\in E^\times$ **2-primitive** if its multiplicative order is exactly $(q^n-1)/2$. Write $T_{q,n}$ for the set of ground-field traces of these elements:

$$
T_{q,n}=\left\{\sum_{j=0}^{n-1}\xi^{q^j}:\xi\in E^\times,\quad \operatorname{ord}(\xi)=(q^n-1)/2\right\}\subseteq K.
$$

The sum is the trace from $E$ to $K$, not necessarily the trace to the prime field.

**Theorem (Cohen–Kapetanakis).** For $n\ge 3$, one has $T_{q,n}=K$, including the trace $0$. For $n=2$, one has $T_{q,2}=K^\times$ unless $q\in\{3,5,7,9,11,13,31\}$. In those seven cases the entire set is as follows.

| $q$ | $T_{q,2}$ |
| --- | --- |
| $3$ | $\{0\}$ |
| $5$ | $\{\pm2\}$ |
| $7$ | $\{\pm1,\pm2\}$ |
| $9$ | $\{\pm1,\pm i\}$, where $i\in\mathbb F_9$ satisfies $i^2=-1$ |
| $11$ | $\mathbb F_{11}^\times\setminus\{\pm5\}$ |
| $13$ | $\mathbb F_{13}^\times\setminus\{\pm2\}$ |
| $31$ | $\mathbb F_{31}^\times\setminus\{\pm11\}$ |

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md) supplies the fields; the first $n$ powers of the $q$-power Frobenius, starting with the identity, give the Galois automorphisms of $E/K$ (`FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow`), whose sum on $\xi$ gives its trace (`Algebra.trace_eq_sum_automorphisms`).
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) gives the least positive exponent sending $\xi$ to $1$ in $E^\times$; the required order is half of $q^n-1$, not $q^n-1$.

## Proof depends on

- Lemma 2.1 reduces the existence problem to extensions of prime degree using intermediate fields and transitivity of the trace.
- For prime $n$ with $(q^n-1)/2$ even, Proposition 3.3 counts nonzero squares of prescribed trace, with the quadratic case of that count restricted to nonzero prescribed trace.
- The estimates and sieves in §§5–8 establish existence in the cases they cover, and §9 checks the remaining fields and identifies the exact quadratic trace sets in Table 2.

## Expansion

Formalize the exact-order condition and the image of the relative trace on that subset, distinguishing the unrestricted trace set in degree at least three from the quadratic cases.

## Related results

- [Existence criterion for a primitive 2-normal element](https://github.com/facebookresearch/atlas-lean/pull/48389) uses a different condition: the element has full multiplicative order, and its Frobenius conjugates span a subspace of codimension two over the ground field.

## Sources

- Stephen D. Cohen and Giorgos Kapetanakis, [*The trace of primitive and 2-primitive elements, revisited*](http://www.seams-bull-math.ynu.edu.cn/downloadfile.jsp?filemenu=_202402&filename=02_48%282%29.pdf), *Southeast Asian Bulletin of Mathematics* **48** (2024), no. 2, 161–184; Zbl 1549.11181. Locators for the [authors’ arXiv:2108.08066v1](https://arxiv.org/pdf/2108.08066v1): definitions on p. 1; Theorem 1.2 and the quadratic trace-zero remark on p. 2; Lemma 2.1 on pp. 2–3; Proposition 3.3 on pp. 5–6; §§5–9 on pp. 7–21, especially Table 2 on p. 21.
- For the Lean trace description only: [`FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Basic.lean#L403) and [`Algebra.trace_eq_sum_automorphisms`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L260).
