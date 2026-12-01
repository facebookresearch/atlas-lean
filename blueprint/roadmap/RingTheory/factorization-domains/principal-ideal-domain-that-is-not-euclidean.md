# A principal ideal domain with no ℕ-valued Euclidean function

Let $\omega = (1 + \sqrt{-19})/2 \in \mathbb{C}$, a root of $X^2 - X + 5$, and let $R = \mathbb{Z}[\omega] = \{x + y\omega : x, y \in \mathbb{Z}\}$, a [subring of $\mathbb{C}$ containing the identity](../../Algebra/rings-and-fields/subring-with-identity.md). Then $R$ is a [principal ideal domain](principal-ideal-ring.md), and $R$ is not Euclidean in the classical sense: there is no function $d \colon R \setminus \{0\} \to \mathbb{N}$ such that for all $x, b \in R$ with $b \ne 0$ there are $q, r \in R$ with $x = bq + r$ and either $r = 0$ or $d(r) < d(b)$. So the class of principal ideal domains is strictly larger than the class of Euclidean domains in the classical sense. The statement is made for Euclidean functions with values in $\mathbb{N}$, the notion its sources prove it for, and not for Mathlib's more general Euclidean domains, whose well-founded relation need not come from a function to $\mathbb{N}$; the universal-side-divisor argument extends there, using a nonzero nonunit that is minimal for the relation, but this page keeps the scope its sources state.

The norm $N(x + y\omega) = x^2 + xy + 5y^2 = (x + y/2)^2 + 19y^2/4$ is multiplicative, its values on nonzero elements are positive, the units of $R$ are $\pm 1$, and no element has norm $2$ or $3$. The ring is not a field, so a Euclidean function $d$ to $\mathbb{N}$ would give a universal side divisor $a$, which would make $R/(a)$ have two or three elements, so $a$ would divide $2$ or $3$; the only nonunit divisors are $\pm 2$ and $\pm 3$, whose quotients have $4$ and $9$ elements. That $R$ is a principal ideal domain rests on the norm inequality: for all nonzero $x, y \in R$ with $y \nmid x$ there are $a, b \in R$ with $0 < N(ax + by) < N(y)$. Since $N$ extends multiplicatively to the field $\mathbb{Q}(\sqrt{-19})$ and $N(ax + by) = N(y)N(az + b)$ for $z = x/y$, this amounts to finding, for every $z \in \mathbb{Q}(\sqrt{-19})$ not in $R$, elements $a, b \in R$ with $0 < N(az + b) < 1$. Conrad states the inequality and refers to the literature for its verification, which is not reproduced here, and Lemmermeyer records that the Dedekind–Hasse test with $f = N$ has been used to prove that $R$ is a principal ideal domain; given the inequality, the Dedekind–Hasse criterion for $f = N$, which vanishes exactly at $0$, shows that $R$ is a principal ideal domain. It is an elective topic of the undergraduate route.

## Depends on

- [Subring containing the identity](../../Algebra/rings-and-fields/subring-with-identity.md)
- [Principal ideal ring and principal ideal domain](principal-ideal-ring.md)

## Proof depends on

- [Dedekind–Hasse criterion for principal ideal domains](dedekind-hasse-criterion.md)
- [A Euclidean domain in the classical sense that is not a field has a universal side divisor](euclidean-domain-has-universal-side-divisor.md)
- [Quotient ring of a commutative ring by an ideal](../commutative-rings/quotient-ring.md)

## Sources

- Keith Conrad, *Remarks about Euclidean domains*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf, Definition 1.2, Theorem 5.22 and Section 5, for the non-Euclidean half in full, for Euclidean functions with values in $\mathbb{N}$, and for the statement of the norm inequality used in the principal ideal half.
- Franz Lemmermeyer, *The Euclidean algorithm in algebraic number fields*, Expo. Math. 13 (1995), 385–416, updated version of 14 February 2004, http://www.fen.bilkent.edu.tr/~franz/publ/survey.pdf, Proposition 4.1, which states that the ring of integers of $\mathbb{Q}(\sqrt{-19})$, the ring $R$ above, is not Euclidean for its Section 2 notion, a Euclidean function with values in $\mathbb{N}$, and the remark after Proposition 4.3 that the Dedekind–Hasse test with $f = N$ has often been applied to show that this ring is a principal ideal domain.
