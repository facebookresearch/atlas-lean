# A principal ideal domain that is not Euclidean

Let $\omega = (1 + \sqrt{-19})/2 \in \mathbb{C}$, a root of $X^2 - X + 5$, and let $R = \mathbb{Z}[\omega] = \{x + y\omega : x, y \in \mathbb{Z}\}$, a [subring of $\mathbb{C}$ containing the identity](../../Algebra/rings-and-fields/subring-with-identity.md). Then $R$ is a [principal ideal domain](principal-ideal-ring.md), and $R$ is not a [Euclidean domain](euclidean-domain.md): no quotient and remainder functions and well-founded relation on $R$ satisfy the axioms of a Euclidean domain. So the class of principal ideal domains is strictly larger than the class of Euclidean domains.

The norm $N(x + y\omega) = x^2 + xy + 5y^2 = (x + y/2)^2 + 19y^2/4$ is multiplicative, its values on nonzero elements are positive, the units of $R$ are $\pm 1$, and no element has norm $2$ or $3$. The ring is not a field, and a universal side divisor $a$ would make $R/(a)$ have two or three elements, so $a$ would divide $2$ or $3$; the only nonunit divisors are $\pm 2$ and $\pm 3$, whose quotients have $4$ and $9$ elements. That $R$ is a principal ideal domain is the remaining step, owned by this page as a step of its proof: for all nonzero $x, y \in R$ with $y \nmid x$ there are $a, b \in R$ with $0 < N(ax + by) < N(y)$. Since $N$ extends multiplicatively to the field $\mathbb{Q}(\sqrt{-19})$ and $N(ax + by) = N(y)N(az + b)$ for $z = x/y$, this amounts to finding, for every $z \in \mathbb{Q}(\sqrt{-19})$ not in $R$, elements $a, b \in R$ with $0 < N(az + b) < 1$. The source asserts this inequality and refers to the literature for its verification, so the verification is part of this page's proof; given it, the Dedekind–Hasse criterion for $N$ shows that $R$ is a principal ideal domain. It is an elective topic of the undergraduate route.

## Depends on

- [Subring containing the identity](../../Algebra/rings-and-fields/subring-with-identity.md)
- [Principal ideal ring and principal ideal domain](principal-ideal-ring.md)
- [Euclidean domain](euclidean-domain.md)

## Proof depends on

- [Dedekind–Hasse criterion for principal ideal domains](dedekind-hasse-criterion.md)
- [A Euclidean domain that is not a field has a universal side divisor](euclidean-domain-has-universal-side-divisor.md)
- [Quotient ring of a commutative ring by an ideal](../commutative-rings/quotient-ring.md)

## Sources

- Keith Conrad, *Remarks about Euclidean domains*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf, Theorem 5.22 and Section 5, for the non-Euclidean half in full and for the statement of the norm inequality used in the principal ideal half.
