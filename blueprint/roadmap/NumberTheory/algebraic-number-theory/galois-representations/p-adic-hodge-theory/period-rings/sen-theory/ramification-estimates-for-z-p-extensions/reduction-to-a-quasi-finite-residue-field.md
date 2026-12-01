# Reduction of a totally ramified extension to a quasi-finite residue field

This node is still to be broken down. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang whose residue field $k$ is algebraically closed, and $L/K$ a totally ramified finite Galois extension with group $G$. Then there are a quasi-finite field $k_0$ whose algebraic closure is $k$, a finite extension $K_1$ of $K_0 = W(k_0)[1/p]$ inside $K$, and a finite totally ramified Galois extension $L_1/K_1$ inside $L$ such that

1. $K/K_1$ is unramified, so that $L_1$ and $K$ are linearly disjoint over $K_1$, and
2. $L_1K = L$.

Then restriction to $L_1$ is an isomorphism $\operatorname{Gal}(L/K) \cong \operatorname{Gal}(L_1/K_1)$ that identifies the ramification groups of the two extensions, in the lower numbering of [Ramification groups of a finite Galois extension of local fields](../../../../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md) and in the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), and the residue field of $K_1$, a finite extension of $k_0$, is quasi-finite. This is the reduction in Fontaine–Ouyang's proof of their Proposition 1.85.

## Depends on

- [Ramification groups of a finite Galois extension of local fields](../../../../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md), for the groups $G_i$
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the groups $G^v$

## Proof depends on

- [Ramification groups after completed unramified base change](ramification-groups-after-completed-unramified-base-change.md), for the identification of the ramification groups along an unramified base change, by a generator of the rings of integers
- the steps listed under Expansion

## Expansion

A good expansion states and links:

1. an algebraically closed field $k$ of characteristic $p$ is the algebraic closure of a quasi-finite subfield $k_0$;
2. the descent of $L/K$ to a finite totally ramified extension $L_1/K_1$ with $K_1$ finite over $W(k_0)[1/p]$, $K/K_1$ unramified and $L_1K = L$;
3. a finite extension of a quasi-finite field is quasi-finite.

The inputs these steps need are missing: neither Mathlib nor `main` has a theory of quasi-finite fields (Mathlib's `Algebra.QuasiFinite` is the finite-fibre notion for algebras, a different one), and no source for steps 1–3 is cited on this page yet.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Proposition 1.85, p. 33.
