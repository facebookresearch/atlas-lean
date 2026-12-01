# Isogeny is an equivalence relation on abelian varieties

Let $\alpha \colon A \to B$ be an [isogeny](../is-isogeny.md) of
[abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a field $k$.
Then there are an integer $n \ge 1$ and an isogeny $\beta \colon B \to A$ such that $\beta \circ
\alpha = n_A$ and $\alpha \circ \beta = n_B$, where $n_A$ is multiplication by $n$ on $A$.
Consequently, writing $A \sim B$ when there is an isogeny $A \to B$, the relation $\sim$ is an
equivalence relation on abelian varieties over $k$.

For the first statement, choose $n \ge 1$ such that $\operatorname{Ker}(\alpha) \subset A[n]$, where
$A[n] = \operatorname{Ker}(n_A)$. As $B$ is the quotient of $A$ by $\operatorname{Ker}(\alpha)$, the
homomorphism $n_A$, which vanishes on $\operatorname{Ker}(\alpha)$, factors as $\beta \circ \alpha$
for a unique homomorphism $\beta$. Then $\alpha \circ \beta \circ \alpha = \alpha \circ n_A = n_B
\circ \alpha$, so $\alpha \circ \beta = n_B$ as $\alpha$ is faithfully flat. Since $n_A$ is
surjective, so is $\beta$, and its kernel lies in $B[n]$, which is finite, so $\beta$ is an isogeny.
For the relation, the identity is an isogeny, a composite of isogenies is one, and $\beta$ gives
the symmetry.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the existence of $n$: the kernel of $\alpha$ is a finite commutative group scheme over $k$, and
  such a group scheme is killed by some integer $n \ge 1$;
- the isogeny $\alpha$ as the quotient of $A$ by its kernel: a homomorphism from $A$ that vanishes
  on $\operatorname{Ker}(\alpha)$ factors uniquely through $\alpha$ (Milne derives this from his
  Proposition I.8.10 on quotients by finite groups and the universal property of quotients);
- composites of isogenies are isogenies, and a surjective homomorphism of abelian varieties with
  finite kernel is an isogeny.

## Depends on

- [Abelian Scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Isogeny of abelian schemes](../is-isogeny.md), for isogenies

## Proof depends on

- [Isogenies of abelian schemes](../../abelian-schemes/isogenies-of-abelian-schemes.md), for the finite flat kernel of
  an isogeny (its item 1) and for $n_A$ and $A[n]$ (its item 2)

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Remark 8.6, p. 36 (an isogeny $\alpha$
  with $\operatorname{Ker}(\alpha) \subset A_n$ factors $n$ as $\beta \circ \alpha$, by Proposition
  8.10, p. 38, and the universal properties of quotients); the opening of §10, p. 42 ($\sim$ is an
  equivalence relation because of 8.6).
