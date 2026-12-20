# Root permutations of truncated binomial expansions

For integers $r\ge2$ and $t\ge1$, let

$$
p_{r,t}(X)=\sum_{j=0}^r\binom{t+j}{j}X^j,
\qquad G_{r,t}=\operatorname{Gal}(p_{r,t}/\mathbb Q).
$$

Here $G_{r,t}$ is the automorphism group of the splitting field over $\mathbb Q$, acting on the roots. To identify the binomial section, put $n=t+r+1$ and set $q_{r,n}(X)=\sum_{j=0}^r\binom{n}{j}X^j$. Write $\widetilde p_{r,t}(X)=X^r p_{r,t}(1/X)$. The identity

$$
\widetilde p_{r,t}(X+1)=X^r q_{r,t+r+1}(1/X)
$$

relates the four polynomials $p_{r,t}(X)$, $\widetilde p_{r,t}(X)$, $\widetilde p_{r,t}(X+1)$ and $q_{r,t+r+1}(X-1)$, which have the same root action up to relabeling of the roots (§1 and Theorem 1, v1, pp. 1–2).

**Theorem 1 (Filaseta–Moy).**

- Fix $r\ge2$ with $r\ne6$. There is a threshold $t_0(r)$ such that $G_{r,t}$ is the full symmetric group $S_r$ on the roots for every $t\ge t_0(r)$.
- For $r=6$, let $E(T)$ count the positive integers $t\le T$ for which the action is not $S_6$. Then $E(T)=O(\log T)$ as $T\to\infty$. For every sufficiently large exceptional $t$, the root action is the transitive degree-six action of $\mathrm{PGL}_2(\mathbb F_5)$, a group abstractly isomorphic to $S_5$.

The bound means $E(T)\le C\log T$ for some constant $C$ and all sufficiently large $T$. It does not assert that infinitely many exceptional values exist (v1, p. 3).

## Depends on

- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) gives the coefficient convention, here over $\mathbb Q$; the coefficients use the ordinary binomial numbers `Nat.choose` and $\widetilde p$ reverses those coefficients.
- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md) supplies the field whose automorphisms form `Polynomial.Gal`; $G_{r,t}$ is the [Galois group](../cubic-and-quartic-galois-groups/galois-group-of-a-polynomial.md) of $p_{r,t}$ over $\mathbb Q$, and [The Galois group acts faithfully on the roots](../../galois-correspondence-and-fixed-fields/faithful-permutation-of-roots.md) (`Polynomial.Gal.galActionHom_injective`) gives their faithful action on the roots. The [Symmetric group: the group of permutations of a set](../../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) contains all permutations of the root set.
- In the exceptional action, $\mathrm{PGL}_2(\mathbb F_5)$ consists of the invertible two-by-two matrices over $\mathbb F_5$ modulo nonzero scalar matrices (the same quotient construction as [Projective general linear group of degree two](../../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/pgl.md), here over the finite field itself). Its [Transitive action](../../../../../GroupTheory/permutation-groups/group-actions/transitive-action.md) is on the six points of the [Projective Line](../../../../../GroupTheory/abelian-groups/cyclic-subgroups-z-mod-square/projective-line.md) over $\mathbb F_5$, not the usual action of $S_5$ on five letters.

## Proof depends on

- The fixed-degree irreducibility result recalled in §1 and at the start of §4 makes the root action transitive for all sufficiently large $t$, with distinct roots by [Separability of irreducibles in characteristic zero](../../../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/irreducibles-in-characteristic-zero.md) (v1, pp. 1–2, 8).
- Lemmas 3–4 give the common discriminant of the four polynomials and show that it is eventually nonsquare for each fixed $r$, excluding containment in the [Alternating group on a finite set](../../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md) (v1, pp. 4–8).
- Lemmas 1–2 and §4 use slopes of the lower hull of $(j,v_p(a_{r-j}))$, where $v_p$ is the exponent of $p$ in a nonzero coefficient, to obtain permutations with prescribed cycles (see [Cycle: a nonidentity permutation whose moved points form one orbit](../../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/cycle.md)): for large $t$ these arguments give $S_r$ when $r\ne6$, whereas in degree six transitivity, a 5-cycle and the nonsquare discriminant leave $S_6$ and $\mathrm{PGL}_2(\mathbb F_5)$ (v1, pp. 3–4, 8–10).
- In degree six an element of cycle type $(2,4)$ rules out the projective group; the remaining possible large exceptions satisfy $t+5=au^2$, $t+3=bv^2$ for positive divisors $a,b$ of $6$, and the exponentially growing Pell families for $au^2-bv^2=2$ give the logarithmic upper bound (§4, (6) and Table 1, v1, pp. 10–11).

## Remarks

The source's claims beyond the statement above. The degree-six candidates that the proof obtains from the Pell equations need not actually be exceptions (v1, p. 11).

## Expansion

Identify the four root actions by the reciprocal and translation maps, keeping the eventual symmetric-group assertion separate from the upper bound on the sextic exceptional set.

## Related results

- [Irreducibility of a truncated binomial expansion](../../../../../Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/truncated-binomial-expansions/rational-irreducibility.md) gives a sufficient finite range for irreducibility over $\mathbb Q$, not the splitting-field group.

## Sources

- Michael Filaseta and Richard Moy, [*On the Galois group over $\mathbb Q$ of a truncated binomial expansion*](https://doi.org/10.4064/cm7474-3-2018), *Colloq. Math.* **154** (2018), no. 2, 295–308. Locators for [arXiv:1803.02754v1](https://arxiv.org/pdf/1803.02754v1): §1 and Theorem 1, pp. 1–2; qualifications, pp. 3, 11; Lemmas 1–4, pp. 3–8; proof in §4, pp. 8–11.
