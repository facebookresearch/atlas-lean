# Conforming bisection refinements and the adaptive finite element loop for the Poisson problem

The standard adaptive finite element method for the Poisson problem works on the conforming triangulations obtained from an initial triangulation by repeated bisection of simplices, computes Galerkin solutions on them, estimates the error with a residual estimator scaled by element volumes, marks elements by Dörfler's criterion and refines by bisection.

Let $\Omega \subset \mathbb{R}^d$, $d \ge 2$, be a bounded polyhedral domain and let $\mathcal{T}_0$ be a conforming triangulation of $\Omega$ into $d$-simplices.

1. (**Bisection forests and conforming refinements**) Fix a bisection rule that splits every $d$-simplex into two subsimplices of equal volume, such that all simplices it generates from $\mathcal{T}_0$ are uniformly shape regular: the ratio of the diameter of a simplex to the radius of its largest inscribed ball is at most a constant controlled by $\mathcal{T}_0$ alone (for $d = 2$, newest-vertex bisection). Applied repeatedly to the elements of $\mathcal{T}_0$, it generates the master forest $\mathbb{F}$: a family of binary trees of infinite depth whose roots are the elements of $\mathcal{T}_0$ and in which the two successors of a simplex are its two children. A forest is a finite set $\mathcal{F} \subset \mathbb{F}$ with $\mathcal{T}_0 \subseteq \mathcal{F}$ such that every node of $\mathcal{F} \setminus \mathcal{T}_0$ has its predecessor in $\mathcal{F}$ and every node of $\mathcal{F}$ has either both of its successors or none of them in $\mathcal{F}$. The leaves of $\mathcal{F}$ (its nodes with no successor in $\mathcal{F}$) form a subdivision $\mathcal{T}(\mathcal{F})$ of $\Omega$ into simplices, which need not be conforming. The class of conforming bisection refinements of $\mathcal{T}_0$ is

    $$
    \mathbb{T} := \{ \mathcal{T}(\mathcal{F}) : \mathcal{F} \subset \mathbb{F} \text{ is a forest and } \mathcal{T}(\mathcal{F}) \text{ is a conforming triangulation of } \Omega \}.
    $$

    For forests $\mathcal{F} \subseteq \mathcal{F}_*$, the subdivision $\mathcal{T}_* = \mathcal{T}(\mathcal{F}_*)$ is called a refinement of $\mathcal{T} = \mathcal{T}(\mathcal{F})$, written $\mathcal{T} \le \mathcal{T}_*$, and $\mathcal{R}_{\mathcal{T} \to \mathcal{T}_*} := \mathcal{T} \setminus \mathcal{T}_*$ is its set of refined elements. The overlay of $\mathcal{T} = \mathcal{T}(\mathcal{F})$ and $\mathcal{T}_* = \mathcal{T}(\mathcal{F}_*)$ is $\mathcal{T} \oplus \mathcal{T}_* := \mathcal{T}(\mathcal{F} \cup \mathcal{F}_*)$. For a real number $N \ge 0$, $\mathbb{T}_N := \{\mathcal{T} \in \mathbb{T} : \#\mathcal{T} - \#\mathcal{T}_0 \le N\}$. Each simplex $T$ has the mesh size $h_T := |T|^{1/d}$, where $|T|$ is its volume.

2. (**Discrete problem**) Fix a polynomial degree $r \ge 1$ and $f \in L^2(\Omega)$, and let $u \in H^1_0(\Omega)$ be the weak solution of $-\Delta u = f$ in $\Omega$, $u = 0$ on $\partial\Omega$, that is, $\int_\Omega \nabla u \cdot \nabla v \, dx = \int_\Omega f v \, dx$ for all $v \in H^1_0(\Omega)$. For $\mathcal{T} \in \mathbb{T}$ let $\mathbb{V}(\mathcal{T}) := \{V \in H^1_0(\Omega) : V|_T \text{ is a polynomial of degree at most } r \text{ for every } T \in \mathcal{T}\}$, and let $U_{\mathcal{T}} \in \mathbb{V}(\mathcal{T})$ be the Galerkin solution: $\int_\Omega \nabla U_{\mathcal{T}} \cdot \nabla V \, dx = \int_\Omega f V \, dx$ for all $V \in \mathbb{V}(\mathcal{T})$. The error is measured in the energy norm $\|\nabla v\|_{L^2(\Omega)}$.

3. (**Residual estimator and oscillation**) For $\mathcal{T} \in \mathbb{T}$, $V \in \mathbb{V}(\mathcal{T})$ and $T \in \mathcal{T}$, the error indicator is

    $$
    \eta_{\mathcal{T}}(V, T)^2 := h_T^2 \, \|f + \Delta V\|_{L^2(T)}^2 + h_T \, \|[\![\nabla V]\!] \cdot \nu\|_{L^2(\partial T \cap \Omega)}^2,
    $$

    where $\Delta V$ is taken on $T$, $[\![\nabla V]\!] \cdot \nu$ is the jump of the normal derivative of $V$ across each interior side of $\mathcal{T}$ (a $(d-1)$-face shared by two elements) with respect to a unit normal $\nu$ of that side, and for $\mathcal{S} \subseteq \mathcal{T}$ one writes $\eta_{\mathcal{T}}(V, \mathcal{S})^2 := \sum_{T \in \mathcal{S}} \eta_{\mathcal{T}}(V, T)^2$. The oscillation of $f$ on $\mathcal{T}$ is

    $$
    \operatorname{osc}_{\mathcal{T}}(f)^2 := \sum_{T \in \mathcal{T}} h_T^2 \, \|f - \Pi_T f\|_{L^2(T)}^2,
    $$

    where $\Pi_T$ is the $L^2(T)$-orthogonal projection onto the polynomials of degree at most $2r - 2$ on $T$ (the mean value on $T$ when $r = 1$).

4. (**Refinement and the adaptive loop**) Fix an integer $b \ge 1$. A refinement procedure $\mathrm{REFINE}$ assigns to every $\mathcal{T} \in \mathbb{T}$ and every $\mathcal{M} \subseteq \mathcal{T}$ a triangulation $\mathcal{T}_* = \mathrm{REFINE}(\mathcal{T}, \mathcal{M}) \in \mathbb{T}$ with $\mathcal{T} \le \mathcal{T}_*$ in which every element of $\mathcal{M}$ is bisected at least $b$ times: every element $T' \in \mathcal{T}_*$ contained in an element $T \in \mathcal{M}$ arises from $T$ by at least $b$ successive bisections, so that $|T'| \le 2^{-b} |T|$ and $h_{T'} \le 2^{-b/d} h_T$. In particular $\mathcal{M} \subseteq \mathcal{R}_{\mathcal{T} \to \mathcal{T}_*}$. Further elements may be bisected to keep $\mathcal{T}_*$ conforming. Given a marking parameter $\theta \in (0, 1]$, the adaptive loop (AFEM) starts from $\mathcal{T}_0$ and, for $k = 0, 1, 2, \dots$, computes $U_k := U_{\mathcal{T}_k}$ (SOLVE), the indicators $\eta_{\mathcal{T}_k}(U_k, T)$ for $T \in \mathcal{T}_k$ (ESTIMATE), a set $\mathcal{M}_k \subseteq \mathcal{T}_k$ with Dörfler's property

    $$
    \eta_{\mathcal{T}_k}(U_k, \mathcal{M}_k) \ge \theta \, \eta_{\mathcal{T}_k}(U_k, \mathcal{T}_k)
    $$

    (MARK), and $\mathcal{T}_{k+1} := \mathrm{REFINE}(\mathcal{T}_k, \mathcal{M}_k)$ (REFINE). One writes $\eta_k := \eta_{\mathcal{T}_k}(U_k, \mathcal{T}_k)$ and $\operatorname{osc}_k := \operatorname{osc}_{\mathcal{T}_k}(f)$.

## Depends on

- [Dörfler bulk marking and the adaptive finite element loop (AFEM)](dorfler-marking-and-adaptive-fem-loop.md)
- [Sobolev space $H^1_0(U)$](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Weak solution of a divergence-form elliptic equation](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md)
- [Galerkin solution](../../c-a-s-lemma/galerkin-solution.md)
- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The source treats the operator $-\operatorname{div}(A \nabla u) + c u$ with symmetric positive definite, piecewise Lipschitz $A$ and nonnegative $c \in L^\infty(\Omega)$ (§2.1); this page takes $A = I$ and $c = 0$. Its oscillation depends in general on the discrete function, and for coefficients that are piecewise polynomials of degree at most $r$ ($A$) and $r - 2$ ($c$) over $\mathcal{T}_0$ it reduces to the oscillation of $f$ above (§5.1). Its procedure $\mathrm{REFINE}$ implements iterative or recursive bisection; when it relies on recursive bisection, the refinement edges of $\mathcal{T}_0$ must satisfy compatibility conditions (§2.6). By the properties of bisection, the constants that depend on the shape regularity of the triangulations in $\mathbb{T}$ are bounded in terms of $\mathcal{T}_0$ alone (§2.2).

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), Section 2 (§§2.1–2.7), §3.1, proof of Corollary 3.4 (the volume bound $|T'| \le 2^{-b}|T|$ for the elements inside a marked element), and §5.1.
