# Reduced characteristic polynomials at a ramified prime

Let $a, b \in \mathbb{Q}^\times$ and
let $p \in \Delta_{a,b}$ be a prime that ramifies in $H_{a,b}$. A monic polynomial
$f \in \mathbb{Q}_p[x]$ of degree $2$ is the reduced characteristic polynomial
$x^2 - \operatorname{trd}(\alpha)\, x + \operatorname{nrd}(\alpha)$ of some
$\alpha = x_1 + x_2 i + x_3 j + x_4 ij \in H_{a,b} \otimes \mathbb{Q}_p$ = `ℍ[ℚ_[p],a,b]`, with
$\operatorname{trd}(\alpha) = 2x_1$ and
$\operatorname{nrd}(\alpha) = x_1^2 - a x_2^2 - b x_3^2 + ab x_4^2$, if and only if $f$ is
irreducible or $f = (x - r)^2$ for some $r \in \mathbb{Q}_p$, that is, $f$ is a power of a monic
irreducible polynomial.

The proof: the norm form is anisotropic
(`Rat.normForm_eq_zero_of_mem_quaternionRamifiedPrimes`). For $\alpha \notin \mathbb{Q}_p$, a root
$r$ of the reduced characteristic polynomial would give $\operatorname{nrd}(\alpha - r) = 0$ with
$\alpha - r \ne 0$. Conversely, for irreducible $f = x^2 + c_1 x + c_0$ the discriminant
$d = c_1^2 - 4c_0$ is not a square, so the anisotropic ternary form
$-a y_2^2 - b y_3^2 + ab y_4^2$ takes the value $-d/4$
(`padicHilbertSymbol.exists_ternary_eq_iff_not_isSquare`), and $\alpha = -c_1/2 + y_2 i + y_3 j +
y_4 ij$ has reduced characteristic polynomial $f$.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.1(ii), p. 3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "Now suppose that $p \in \Delta_{a,b}$. Then $H_{a,b} \otimes \mathbb{Q}_p$ is the ramified quaternion algebra over $\mathbb{Q}_p$, and $x^2 - sx + 1$ is a reduced characteristic polynomial if and only if it is a power of a monic irreducible polynomial in $\mathbb{Q}_p[x]$." The statement here is for every monic quadratic, not only $x^2 - sx + 1$.
