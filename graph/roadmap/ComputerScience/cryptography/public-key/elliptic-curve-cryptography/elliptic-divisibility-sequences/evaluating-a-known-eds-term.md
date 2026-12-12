# Evaluating an EDS term at a known index

Let $E$ be an elliptic curve given by a Weierstrass equation over the finite field $\mathbb F_q$, and let $P\in E(\mathbb F_q)$ have order at least $4$. Given a positive integer $t$ in binary, the term $W_{E,P}(t)=\psi_t(P)$ can be computed using $O(\log t)$ field operations. With the paper's cost bound $O((\log q)^2)$ for a field operation, the time is $O((\log t)(\log q)^2)$ as $t$ grows. At $t=1$ the answer is $1$.

## Proof sketch

Lauter and Stange follow Shipsey's double-and-add calculation. A block centered at $i$ consists of the eight terms from $W_{E,P}(i-3)$ through $W_{E,P}(i+4)$. Starting with the block centered at $1$, the binary digits of $t$ select successive centers $2i$ or $2i+1$. The odd- and even-index division-polynomial identities evaluated at $P$ give the next block in a bounded number of field operations. The denominator in the even step is $W_{E,P}(2)$, which does not vanish since $[2]P\ne O$. There are $O(\log t)$ block steps.

## Depends on

- [Elliptic divisibility sequence associated to a point](sequence-associated-to-a-point.md)

## Proof depends on

- [Odd-index division-polynomial identity](odd-index-division-polynomial.md)
- [Even-index division-polynomial identity](even-index-division-polynomial.md)
- [Vanishing of a division polynomial at a torsion point](../../../../../AlgebraicGeometry/not-yet-classified/smul-some-eq-zero-iff.md)

## Sources

- K. E. Lauter and K. E. Stange, [*The elliptic curve discrete logarithm problem and equivalent hard problems for elliptic divisibility sequences*](https://doi.org/10.1007/978-3-642-04159-4_20), SAC 2008, LNCS 5381 (2009), 309–327. [arXiv:0803.0728v2](https://arxiv.org/abs/0803.0728v2), §4, Theorem 7 and its proof (after Rachel Shipsey, *Elliptic Divisibility Sequences*, PhD thesis, 2001, Theorem 3.4.1); §9 for the two block transitions, and §2, Theorem 2 for the vanishing criterion.
