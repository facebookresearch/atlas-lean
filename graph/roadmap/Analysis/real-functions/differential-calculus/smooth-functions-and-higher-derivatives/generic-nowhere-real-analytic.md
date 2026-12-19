# A generic smooth function is nowhere real analytic

In $X=C^\infty([0,1],\mathbb R)$, the functions that are real analytic at no point of $[0,1]$ contain a dense $G_\delta$. In particular they form a residual set: their complement is meagre. Here smoothness means that $f$ and its derivatives of every order on $(0,1)$ extend continuously to the closed interval, with the given values of $f$ at the endpoints. Derivatives at $0$ are taken from the right and at $1$ from the left. Analyticity at $x$, even at an endpoint, means agreement with a convergent real power series centred at $x$ on a relative neighbourhood of $x$; convergence of the Taylor series alone does not suffice.

The Fréchet topology on $X$ is given by the seminorms $p_j(f)=\max_{[0,1]}|f^{(j)}|$, starting with $f^{(0)}=f$. These maxima are finite because each derivative is continuous on the compact interval. A basic neighbourhood controls just finitely many of them. The compatible metric $d(f,g)=\sum_{j\ge0}2^{-j-1}\min\{1,p_j(f-g)\}$ is complete. Indeed, for a Cauchy sequence $(f_n)$ each $f_n^{(j)}$ converges uniformly to a continuous $u_j$. Passing to the limit in the fundamental theorem of calculus gives $u_j(t)-u_j(0)=\int_0^t u_{j+1}(s)\,ds$. Extend the continuous integrand by its endpoint values on the two exterior half-lines. The fundamental theorem then differentiates its primitive on the real line; restriction gives the right derivative at zero and the left derivative at one. Thus $u_0$ has successive derivatives $u_j$, including the stated one-sided derivatives, and $f_n\to u_0$ in every seminorm. In particular $X$ is a Baire space.

## What analyticity forces at a rational point

For $q\in\mathbb Q\cap(0,1)$ and integers $C,m\ge1$, set

$$
F_{q,C,m}=\{f\in X: |f^{(k)}(q)|\le C\,k!\,m^k\text{ for every }k\ge0\}.
$$

If $f$ is analytic anywhere, its local power series is analytic throughout a smaller interval of convergence. That interval contains an interior rational $q$ where it still represents $f$, even if the original centre was an endpoint. At $q$ the Taylor coefficients are $a_k=f^{(k)}(q)/k!$. Choose $0<\rho$ smaller than the radius there. The terms $|a_k|\rho^k$ are bounded, so we may choose $C$ at least their supremum and $m\ge1/\rho$. This puts $f$ in $F_{q,C,m}$. The factor $C$ also bounds $|f(q)|$ at order zero.

## Why each growth bound has empty interior

Each $F_{q,C,m}$ is closed: evaluation of the $k$th derivative at $q$ is continuous, since its change from $f$ to $g$ is at most $p_k(f-g)$ in absolute value. Intersect its closed bounds over $k$.

Fix $f\in F_{q,C,m}$ and a neighbourhood of $f$. It contains all $f+h$ with $p_j(h)<\varepsilon$ for $0\le j\le N$, for some $N\ge0$ and $\varepsilon>0$. Choose an even integer $k>N$. For $\lambda\ge1$ put

$$
h(t)=\tfrac{\varepsilon}{2}\lambda^{-N}\cos(\lambda(t-q)).
$$

For $j\le N$ we have $p_j(h)\le(\varepsilon/2)\lambda^{j-N}\le\varepsilon/2$. But at $q$ the absolute $k$th derivative is exactly $(\varepsilon/2)\lambda^{k-N}$. Choose $\lambda$ so large that this exceeds $2C\,k!\,m^k$. Then $|(f+h)^{(k)}(q)|\ge |h^{(k)}(q)|-|f^{(k)}(q)|>C\,k!\,m^k$. Thus the neighbourhood meets the complement, and $F_{q,C,m}$ is nowhere dense.

By Baire's theorem the intersection $G$ of the complements of these countably many closed sets is a dense $G_\delta$. Every function in $G$ fails the Taylor coefficient bound at every interior rational, so none can be analytic anywhere. This proves **containment**, not equality: a bound on the Taylor coefficients at one point does not say that the series represents the function near that point.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)

## Proof depends on

- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md)
- [Integral of a derivative on an ordered interval](../../integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Derivative of an interval integral at the upper endpoint](../../integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Baire category theorem](../../../../Topology/general-topology/baire-category-theorem.md)

## Sources

- D. Morgenstern, [“Unendlich oft differenzierbare nicht-analytische Funktionen”](https://doi.org/10.1002/mana.19540120106), *Mathematische Nachrichten* 12 (1954), p. 74. The category result concerns smooth functions on a finite closed interval.
- Frédéric Paulin, *Topologie, analyse et calcul différentiel*, preliminary ENS course notes, 2008–2009, [§5.7, Théorème 5.50 and its proof, pp. 176–177](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=176). The numbered statement is existence on the real line; the proof gives the stronger interval category result, which Paulin calls Morgenstern's theorem.
