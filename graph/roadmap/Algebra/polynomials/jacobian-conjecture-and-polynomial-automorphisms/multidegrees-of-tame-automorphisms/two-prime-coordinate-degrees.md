# Two prime coordinate degrees of a tame polynomial automorphism

For a polynomial automorphism $F=(F_1,F_2,F_3)$ of $\mathbb C^3$, the multidegree is the **ordered** triple $(\deg F_1,\deg F_2,\deg F_3)$, where each entry is the total degree of its coordinate polynomial. Call $F$ tame if it is a finite composition of invertible complex linear maps and triangular maps of the form

$$
(x,y,z)\longmapsto \bigl(x,\;y+f(x),\;z+g(x,y)\bigr),\qquad f\in\mathbb C[x],\quad g\in\mathbb C[x,y].
$$

Let $p_1,p_2$ be primes with $3\le p_1<p_2$, and let $d$ be an integer with $d\ge p_2$. There exists a tame polynomial automorphism of $\mathbb C^3$ with multidegree $(p_1,p_2,d)$ if and only if

$$
d=a p_1+b p_2\qquad\text{for some }a,b\in\mathbb Z_{\ge0}.
$$

## Depends on

- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md) and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for polynomial coordinate maps and composition by substitution.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md), for the hypotheses on the first two degrees.
- Karaś, §1 (p. 1), defines the coordinate multidegree and the generators of the tame subgroup.

## Proof depends on

- Karaś’s earlier construction, recalled as Proposition 3 (p. 2), realizes the triple $(p_1,p_2,d)$ by a tame automorphism whenever $d$ is a nonnegative integer combination of $p_1$ and $p_2$.
- Sylvester’s bound, recalled as Theorem 2 (p. 2), puts every gap for $p_1,p_2$ below $(p_1-1)(p_2-1)$.
- The Shestakov–Umirbaev reduction theorem, recalled as Theorem 5 (p. 3), gives an elementary reduction or a reduction of type I–IV when the sum of a tame automorphism’s three coordinate degrees exceeds three.
- The degree conditions in the definitions of reductions of types I–IV (Shestakov–Umirbaev, *The Nagata automorphism is wild*, *Proc. Natl. Acad. Sci. USA* **100** (2003), no. 22, 12561–12563, Definitions 2–4 (not read; unverified)), as Karaś applies them on p. 3, exclude every reduction of type I–IV for the multidegrees in the theorem.
- The Shestakov–Umirbaev degree estimate, recalled as Theorem 4 (p. 2) with Definitions 1–2, bounds from below the degree of a polynomial in a pair of coordinates. By the remark after Theorem 4 (p. 2), the bound still holds when condition (ii) of Definition 1 fails, provided conditions (i) and (iii) still hold, as they do for the two pairs used here. With the degree formula for the Poisson bracket on p. 2, which gives $\deg[F_1,F_2]\ge2$, it is used for the pairs $(F_1,F_2)$ and $(F_1,F_3)$ in the elementary-reduction argument on pp. 3–4.

## Expansion

Formalize the equivalence in Theorem 1, separating the tame construction from the exclusion of reductions for a nonrepresentable third degree.

## Sources

- Marek Karaś, [*Tame automorphisms of $\mathbb C^3$ with multidegree of the form $(p_1,p_2,d_3)$*](https://doi.org/10.4064/ba59-1-4), *Bull. Pol. Acad. Sci. Math.* **59** (2011), no. 1, 27–32. Locators refer to [arXiv:0904.1266v1](https://arxiv.org/pdf/0904.1266v1): definitions and Theorem 1, §1, p. 1; Theorem 2, Proposition 3, Definitions 1–2 and Theorem 4, p. 2; Theorem 5, p. 3; proof of Theorem 1, pp. 3–4.
- Mathlib, [`frobeniusNumber_pair`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/FrobeniusNumber.lean#L59 "frobeniusNumber_pair"), for the largest nonrepresentable integer for two coprime generators greater than one.
