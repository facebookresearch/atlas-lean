# Grothendieck standard conjectures on algebraic cycles

Grothendieck's standard conjectures for a smooth projective variety $X$ consist of the Lefschetz-type conjectures $A(X, h)$ and $B(X)$, the Künneth conjecture $C(X)$, equality of homological and numerical equivalence $D(X)$, and the Hodge-type positivity conjecture $\mathrm{Hdg}(X)$.

Let $X$ be a smooth connected projective variety of dimension $n \ge 0$ over $\mathbb{C}$ (more generally over an algebraically closed field $k$, with a fixed Weil cohomology theory $H^*(-)$ taking values in $K$-vector spaces of characteristic $0$; here we work with Betti cohomology $H^*(X, \mathbb{Q})$). Fix an ample hyperplane section class $h = c_1(\mathcal{O}_X(1)) \in H^2(X, \mathbb{Q})$ with Lefschetz operator $L(\alpha) = h \cup \alpha$, and let $A^p_{\mathrm{hom}}(X) = \operatorname{im}(\mathrm{cl}_{\mathbb{Q}} : \mathrm{CH}^p(X)_{\mathbb{Q}} \to H^{2p}(X, \mathbb{Q}))$ denote the space of algebraic cohomology classes.

Define the **inverse Lefschetz operator** $\Lambda : H^k(X, \mathbb{Q}) \to H^{k-2}(X, \mathbb{Q})$ via the Lefschetz primitive decomposition $H^k(X, \mathbb{Q}) = \bigoplus_{r \ge \max(0, k-n)} L^r P^{k-2r}(X, \mathbb{Q})$ by setting, for every primitive class $x \in P^m(X, \mathbb{Q})$ ($0 \le m \le n$) and integer $r \ge 0$,

$$\Lambda(L^r x) = r(n - m - r + 1)\, L^{r-1} x$$

(with $\Lambda(x) = 0$ for $r = 0$, matching $[L, \Lambda] = (k - n)\operatorname{id}$; Kleiman's normalization $\Lambda_K(L^r x) = L^{r-1} x$ for $r \ge 1$ rescales each primitive summand by a positive rational constant and has equivalent algebraicity).

Grothendieck's five standard conjectures for $(X, h)$ are:

- **Lefschetz-type conjecture $A(X, h)$.** For every $0 \le 2p \le n$, the Hard Lefschetz isomorphism $L^{n-2p} : H^{2p}(X, \mathbb{Q}) \xrightarrow{\sim} H^{2n-2p}(X, \mathbb{Q})$ restricts to an isomorphism $L^{n-2p} : A^p_{\mathrm{hom}}(X) \xrightarrow{\sim} A^{n-p}_{\mathrm{hom}}(X)$.
- **Lefschetz-type conjecture $B(X)$.** The operator $\Lambda : H^k(X, \mathbb{Q}) \to H^{k-2}(X, \mathbb{Q})$ is induced by an algebraic correspondence in $\mathrm{CH}^{n-1}(X \times X)_{\mathbb{Q}}$ (equivalently, the Lefschetz involution $\star_L$ is algebraic).
- **Künneth conjecture $C(X)$.** For each $0 \le k \le 2n$, the Künneth component $\pi_k \in H^{2n-k}(X, \mathbb{Q}) \otimes H^k(X, \mathbb{Q}) \subset H^{2n}(X \times X, \mathbb{Q})$ of the diagonal class $[\Delta_X]$ is algebraic, i.e., lies in $A^n_{\mathrm{hom}}(X \times X)$.
- **Homological versus numerical equivalence $D(X)$.** On $\mathrm{CH}^p(X)_{\mathbb{Q}}$ for every $0 \le p \le n$, a cycle $Z$ is homologically trivial ($\mathrm{cl}_{\mathbb{Q}}(Z) = 0$) if and only if it is numerically trivial ($\deg(Z \cdot W) = 0$ for all $W \in \mathrm{CH}^{n-p}(X)_{\mathbb{Q}}$).
- **Hodge-type standard conjecture $\mathrm{Hdg}(X)$.** For every $0 \le 2p \le n$, the symmetric bilinear form $(\alpha, \beta) \mapsto (-1)^p \deg(L^{n-2p} \alpha \cup \beta)$ is positive definite on the primitive algebraic subspace $P^p_{\mathrm{alg}}(X) = A^p_{\mathrm{hom}}(X) \cap \ker(L^{n-2p+1})$.

The conjecture $B(X)$ implies $A(X, h)$ and $C(X)$ for $X$, and $A(X \times X, h_1 + h_2)$ for all smooth projective varieties is equivalent to $B(X)$ for all smooth projective varieties.

## Depends on

- [Integral cycle class map and Hodge classes](integral-cycle-class-map-and-hodge-classes.md)
- [Hard Lefschetz theorem for compact Kähler manifolds](../kahler-hodge-theory/hard-lefschetz-theorem-for-kahler-manifolds.md)
- [Hodge–Riemann bilinear relations](../kahler-hodge-theory/hodge-riemann-bilinear-relations.md)

## Proof depends on

- [Integral cycle class map and Hodge classes](integral-cycle-class-map-and-hodge-classes.md)
- [Hard Lefschetz theorem for compact Kähler manifolds](../kahler-hodge-theory/hard-lefschetz-theorem-for-kahler-manifolds.md)
- [Hodge–Riemann bilinear relations](../kahler-hodge-theory/hodge-riemann-bilinear-relations.md)

## Sources

- A. Grothendieck, *Standard conjectures on algebraic cycles*, in *Algebraic Geometry (Internat. Colloq., Tata Inst. Fund. Res., Bombay, 1968)*, Oxford University Press, 1969, pp. 193–199.
- S. L. Kleiman, *The standard conjectures*, in *Motives* (Seattle, WA, 1991), [Proc. Sympos. Pure Math. 55, Part 1, AMS, 1994, pp. 3–20](https://doi.org/10.1090/pspum/055.1/1265519), §2–§5.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, II*](https://doi.org/10.1017/CBO9780511615177), Cambridge Studies in Advanced Mathematics 77, Cambridge University Press, 2003, §11.3, pp. 320–326.
