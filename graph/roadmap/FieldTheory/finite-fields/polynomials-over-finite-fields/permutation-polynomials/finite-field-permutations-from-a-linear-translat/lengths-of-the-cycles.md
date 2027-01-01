# Fixed points and cycle lengths of a translator permutation

Let $q$ be a prime power, $n\ge1$, $K=\mathbb F_q$ and $E=\mathbb F_{q^n}$, with $K$ viewed as a subfield of $E$. Write $p$ for the characteristic. Suppose $\gamma\in E$ is nonzero and $f:E\to K$ satisfies $f(x+u\gamma)=f(x)+ub$ for all $x\in E$, $u\in K$, with a fixed $b\in K\setminus\{-1\}$. The permutation $T(x)=x+\gamma f(x)$ fixes precisely the elements $x$ with $f(x)=0$. Put $N=q^n-|\{x\in E:f(x)=0\}|$.

For every $x\in E$ and every positive integer $k$, the $k$-fold iterate of $T$ is

$$
T^k(x)=x+\gamma f(x)c_k,\qquad
c_k=\begin{cases}
k\cdot 1_K & \text{if } b=0,\\
\dfrac{(1+b)^k-1}{b} & \text{if } b\ne0.
\end{cases}
$$

For a moved point $x$, the return times are the positive integers $k$ with $T^k(x)=x$. The least such $k$ is the length of its cycle.

- If $b=0$, the return times of each moved point are exactly the positive multiples of $p$. The moved points form $N/p$ disjoint cycles, each of length $p$.
- If $b\ne0$, let $m$ be the multiplicative order of $1+b$ in $K^\times$. The return times of each moved point are exactly the positive multiples of $m$. The moved points form $N/m$ disjoint cycles, each of length $m$.

If $N=0$, there are no nontrivial cycles.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Subfield](../../../../../Algebra/rings-and-fields/subfield.md)
- [Characteristic of a field](../../../../extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Linear translator of a finite-field function](linear-translator.md)
- [Symmetric group: the group of permutations of a set](../../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Cycle: a nonidentity permutation whose moved points form one orbit](../../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/cycle.md)
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Cardinality of a finite set](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

- [When a linear translator gives a permutation](permutation-or-equal-fibers.md), for the permutation to which the cycle decomposition applies.
- [Closed form of a first-order affine recurrence](../../../../../Algebra/algebraic-identities/first-order-affine-recurrences/eq-pow-mul-add-geom-sum.md), for the sum of the powers of $1+b$ in the iterate coefficient.
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md), for the return time when $b\ne0$.
- [Minimal period](../../../../../Dynamics/topological-symbolic-dynamics/minimal-period-eq-iff.md)
- [Every permutation of a finite set is a product of disjoint cycles in exactly one way](../../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/disjoint-cycle-decomposition.md)
- [Counting finite types by a bijection](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-using-a-bijection.md)
- [Cardinality of a finite tagged union](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/cardinality-of-a-tagged-union.md)

## Related results

- [Inverse of a permutation defined by a linear translator](inverse-map.md)
- [Permutation polynomial over a finite field](../is-permutation-polynomial.md)

## Sources

- Gohar M. Kyureghyan, [*Constructing permutations of finite fields via linear translators*](https://arxiv.org/pdf/0903.0743v2), arXiv:0903.0743v2 (8 May 2009), §2, equation (2) (pp. 2–3), Lemma 4, equation (6) (p. 6), and the fixed-point observation and Theorem 5(a)–(b) (p. 7). Published in *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061.
