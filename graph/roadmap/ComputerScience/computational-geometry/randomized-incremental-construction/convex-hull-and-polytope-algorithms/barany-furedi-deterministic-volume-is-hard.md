# Bárány–Füredi: deterministic volume approximation is hard

A deterministic algorithm that queries a separation oracle polynomially often cannot bound the volume of a convex body in d dimensions within a ratio better than (cd/log d) to the power d, because the ball, a polytope with few vertices and its polar give identical answers.

**Theorem (Bárány and Füredi, 1987).** Consider convex bodies $K \subseteq \mathbb{R}^d$ with $\operatorname{conv}\{\pm e_1, \dots, \pm e_d\} \subseteq K \subseteq [-1, 1]^d$ (so $K$ contains the ball of radius $d^{-1/2}$ and lies in the ball of radius $d^{1/2}$), accessed through a separation oracle: for a query $x \in \mathbb{Q}^d$ it reports that $x \in K$, or returns $u \in \mathbb{Q}^d$ and $\beta \in \mathbb{Q}$ with $u \cdot x > \beta \ge \max_{z \in K} u \cdot z$. There is an absolute constant $c > 0$ with the following property. For every $a \ge 1$ there is $d_0(a)$ such that for every $d \ge d_0(a)$ and every deterministic algorithm that, on such bodies in $\mathbb{R}^d$, makes at most $d^a$ oracle queries and outputs numbers $0 < \underline{v} \le \overline{v}$ with $\underline{v} \le \operatorname{vol}(K) \le \overline{v}$ (a multiplicative bracket; a nonpositive lower endpoint is regarded as having infinite approximation ratio, so outputs such as $[-1, 2^d]$ are excluded), some such body $K$ forces

$$
\frac{\overline{v}}{\underline{v}} \ge \Bigl(\frac{c\, d}{a \ln d}\Bigr)^{d}.
$$

An algorithm running in time polynomial in the oracle's input size, which is $O(d)$ here, makes at most $d^a$ queries for some $a$ and all large $d$, so its ratio is at least $(c_a d/\ln d)^d$ with $c_a > 0$ depending on its polynomial degree but not on $d$; the paper gives the constant as $c_0(4\pi e a)^{-1}$ with $c_0$ the Bourgain–Milman constant. The paper's oracle also reveals, for each query $x \ne 0$, the boundary points $\pm x/\|x\|$ and the supporting hyperplanes there; the argument below uses only separation answers.

## Expansion

*Common transcript.* Run the algorithm with $K = B^d$, answering a query $x$ by “$x \in K$” if $\|x\| \le 1$ and otherwise by $u = x$ and a rational $\beta(x)$ with $\|x\| \le \beta(x) < \|x\|^2$, a rule depending only on $x$. Let $x_1, \dots, x_m$ ($m \le d^a$) be the queries and $C = \operatorname{conv}\{\pm e_i, \pm x_j/\|x_j\| : x_j \ne 0\}$. Then $C \subseteq B^d \subseteq C^{\circ}$, all three bodies satisfy the cross-polytope and cube guarantee, and each answer above is correct for each of $B^d$, $C$ and $C^{\circ}$: if $\|x_j\| \le 1$ then $x_j \in [0, x_j/\|x_j\|] \subseteq C$; if $\|x_j\| > 1$ then $\max_{z \in C^{\circ}} x_j \cdot z = \|x_j\|$ because $x_j/\|x_j\| \in C$ and $B^d \subseteq C^{\circ}$, while $x_j \cdot x_j > \beta(x_j)$. A deterministic algorithm therefore produces the same output on $C$ and on $C^{\circ}$, so $\underline{v} \le \operatorname{vol}(C)$ and $\overline{v} \ge \operatorname{vol}(C^{\circ})$.

*Power $d$.* Hence $\overline{v}/\underline{v} \ge \operatorname{vol}(C^{\circ})/\operatorname{vol}(C) = \operatorname{vol}(C)\operatorname{vol}(C^{\circ})/\operatorname{vol}(C)^2$. The Bourgain–Milman inequality gives $\operatorname{vol}(C)\operatorname{vol}(C^{\circ}) \ge c_0^d/d!$ for the origin-symmetric body $C$, and Theorem 2 of the paper (via Carathéodory's theorem and a lemma placing every point of a simplex in the ball near a low-dimensional face) bounds the volume of the hull of at most $2(d^a + d) \le d^{a+1}$ points of $B^d$ by $\operatorname{vol}(B^d)\,(C' a \ln d/d)^{d/2}$ for large $d$. Squaring this bound and using $\operatorname{vol}(B^d)^2 = \pi^d/\Gamma(d/2 + 1)^2$ and $d! \le \Gamma(d/2+1)^2\, 2^d$ gives a ratio of at least $(c\, d/(a \ln d))^d$: one factor $(d/\ln d)^{d/2}$ comes from $C$ being small and a second one from its polar being large.

Key unstated prerequisites needed before this node is ready for formalization:

- Separation oracles with a priori inner and outer balls, and adversary arguments for deterministic oracle algorithms
- Polar bodies and the Bourgain–Milman inequality $\operatorname{vol}(K)\operatorname{vol}(K^{\circ}) \ge c_0^d/d!$ for origin-symmetric convex bodies
- The Bárány–Füredi bound on the volume of the convex hull of polynomially many points of the unit ball (Theorem 2)
- Asymptotics of $\operatorname{vol}(B^d)$ via the Gamma function

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Bárány and Z. Füredi, "Computing the volume is difficult", *Discrete & Computational Geometry* 2 (1987), 319–326, [https://doi.org/10.1007/bf02187886](https://doi.org/10.1007/bf02187886) (Theorems 1 and 2; proof of Theorem 1 in Section 2).
