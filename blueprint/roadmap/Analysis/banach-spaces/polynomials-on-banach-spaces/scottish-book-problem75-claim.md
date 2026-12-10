# Scottish Book Problem 75 (Mazur), general Banach-space form

The claim that for every real Banach space $E$, every set $R \subseteq E$, every continuous
polynomial $W : E \to \mathbb{R}$ and every real $\alpha \ne 0$ the following holds: if for some
$\varepsilon > 0$ the values $|W(x)|$ are bounded on the open $\varepsilon$-neighbourhood of $R$,
that is, for the $x \in E$ with $\operatorname{dist}(x, r) < \varepsilon$ for some $r \in R$, then
for some $\delta > 0$ the values $|W(x)|$ are bounded on the open $\delta$-neighbourhood of the
scaled set $\alpha R = \{\alpha r : r \in R\}$. Here a continuous polynomial of degree at most $n$
is a sum $W(x) = \sum_{j=0}^{n} P_j(x, \dots, x)$ with $P_j$ a continuous $j$-linear form on $E$,
the $j = 0$ term being the constant term; by polarization these are exactly the finite sums of
continuous homogeneous polynomials, of every finite degree. The counterexample of Plichko and
Zagorodnyuk has degree two, $W(x) = B(x, x) + \ell(x)$ with $B$ a continuous bilinear form and
$\ell$ a continuous linear functional.

The question is only interesting for polynomials that are not homogeneous: for a homogeneous
$W$ of degree $d$, $W(\alpha x) = \alpha^d W(x)$ transports a bound on the $\varepsilon$-neighbourhood
of $R$ to the $|\alpha|\varepsilon$-neighbourhood of $\alpha R$.

## Sources

- S. Mazur, Problem 75 of the Scottish Book (1935), in Ulam's translation as quoted by V. Pestov, "Two 1935 questions of Mazur about polynomials in Banach spaces: a counter-example", 1997, arXiv:funct-an/9705002, Section 1.
- A. Plichko and A. Zagorodnyuk, "On automatic continuity and three problems of 'The Scottish Book' concerning the boundedness of polynomial functionals", J. Math. Anal. Appl. 220 (1998), 477–494, Section 3, Proposition 6 and its proof, pp. 487–488, <https://doi.org/10.1006/jmaa.1997.5826>, the counterexample of degree two.
