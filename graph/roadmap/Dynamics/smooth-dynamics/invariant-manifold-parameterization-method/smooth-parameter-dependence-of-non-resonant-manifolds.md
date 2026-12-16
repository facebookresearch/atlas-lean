# Joint regularity in parameters of non-resonant invariant manifolds

For a family of maps depending jointly smoothly on a parameter, the parameterization and polynomial dynamics of the non-resonant invariant manifold can be chosen jointly regular in the parameter and the point, losing a fixed number of derivatives.

Let $X$ be a real or complex Banach space, let $U \subseteq X$ be open with $0 \in U$, let $\Lambda$ be an open subset of a Banach space $\Lambda_0$, and let $r \in \mathbb{N} \cup \{\infty, \omega\}$ (where $C^\omega$ means analytic). Let $F : \Lambda \times U \to X$, written $F_\lambda(x) = F(\lambda, x)$, be jointly $C^r$ in $(\lambda, x)$ with $F_\lambda(0) = 0$ for every $\lambda \in \Lambda$. Put $A_\lambda = D_x F_\lambda(0)$, and let $X = X_1 \oplus X_2$ be a direct sum of closed subspaces independent of $\lambda$, with projections $\pi_1, \pi_2$. Spectra, the sets $\Sigma^i$ of $i$-fold products of elements of a set $\Sigma \subseteq \mathbb{C}$, and products of sets of complex numbers are as in [Invariant manifolds tangent to non-resonant invariant subspaces of a map](invariant-manifolds-of-non-resonant-subspaces.md). As in the source, a map is $C^s$ on an open set, for $s \in \mathbb{N}$, when it is $s$ times continuously differentiable there with all derivatives of order at most $s$ bounded on that set; $C^\infty$ means $C^s$ for every $s$.

Assume that, uniformly for all $\lambda \in \Lambda$:

- (0) $F_\lambda$ is a local diffeomorphism; in particular $A_\lambda$ is invertible;
- (1) $A_\lambda X_1 \subseteq X_1$; write $A_{1,\lambda} = \pi_1 A_\lambda|_{X_1}$, $A_{2,\lambda} = \pi_2 A_\lambda|_{X_2}$ and $B_\lambda = \pi_1 A_\lambda|_{X_2}$;
- (2) $\mathrm{Spec}(A_{1,\lambda}) \subseteq \{z \in \mathbb{C} : |z| < 1\}$;
- (3) $0 \notin \mathrm{Spec}(A_{2,\lambda})$;

let $L \ge 1$ be an integer independent of $\lambda$ with

$$\mathrm{Spec}(A_{1,\lambda})^{L+1}\, \mathrm{Spec}(A_\lambda^{-1}) \subseteq \{z \in \mathbb{C} : |z| < 1\},$$

and assume moreover:

- (4) $\mathrm{Spec}(A_{1,\lambda})^i \cap \mathrm{Spec}(A_{2,\lambda}) = \emptyset$ for every integer $i$ with $2 \le i \le L$ (no condition when $L = 1$);
- (5) $L + 1 \le r$.

Then for every $\lambda_0 \in \Lambda$ there are an open neighbourhood $V$ of $\lambda_0$ in $\Lambda$, a bounded open neighbourhood $U_1$ of $0$ in $X_1$, a map $R : V \times X_1 \to X_1$, $R_\lambda(x) = R(\lambda, x)$, which for each $\lambda \in V$ is a polynomial in $x$ of degree at most $L$ with $R_\lambda(0) = 0$ and $D_x R_\lambda(0) = A_{1,\lambda}$, and a map $K : V \times U_1 \to X$, $K_\lambda(x) = K(\lambda, x)$, with

$$F_\lambda \circ K_\lambda = K_\lambda \circ R_\lambda \ \text{ on } U_1, \qquad K_\lambda(0) = 0, \qquad \pi_1 D_x K_\lambda(0) = \mathrm{Id}, \qquad \pi_2 D_x K_\lambda(0) = 0,$$

for every $\lambda \in V$, such that $K$ is $C^{r-L-1}$ jointly in $(\lambda, x) \in V \times U_1$ and the restriction of $R$ to $V \times U_1$ is $C^{r-L}$ jointly in $(\lambda, x)$. The map $R$ itself is defined on all of $V \times X_1$ as a polynomial in $x$, but no boundedness is claimed there: a polynomial need not be bounded on $X_1$. Here $r - L - 1$ and $r - L$ mean $\infty$ when $r = \infty$ and $\omega$ when $r = \omega$. In particular $K_\lambda(U_1)$ is invariant under $F_\lambda$ and tangent to $X_1$ at $0$ for every $\lambda \in V$.

The neighbourhoods $V$ and $U_1$ depend on $\lambda_0$; the statement is local in the parameter.

## Depends on

- [Invariant manifolds tangent to non-resonant invariant subspaces of a map](invariant-manifolds-of-non-resonant-subspaces.md): the notation and hypotheses at a single parameter value.

## Proof depends on

- [Invariant manifolds tangent to non-resonant invariant subspaces of a map](invariant-manifolds-of-non-resonant-subspaces.md): existence of $R_\lambda$ and $K_\lambda$ for each fixed $\lambda$, the starting point of the argument.

## Expansion

A good breakdown follows the source: (i) the parameter-dependent formal step, Lemma 2.2 (p. 335), which produces $R_\lambda$ and a polynomial $K_\lambda^{\le}$ of degree at most $L$ in $x$, both of class $C^i$ in $\lambda$ when $F$ lies in the class $C^{\Sigma_{i,j}}$ with $j \ge L$, solving the invariance equation up to order $L$ at $0$; (ii) the sharper regularity statement Theorem 2.1 (p. 334), in a class of maps of two Banach variables defined in Definition 1.3, from which the theorem follows for finite $r$ (proof of Theorem 1.1, pp. 336–337); (iii) the contraction argument for the correction $K^{>} = K - K^{\le}$ in that class, with the lemmas of §2 such as Lemma 2.5 and Lemma 2.6; (iv) the passage to $r = \infty$ via uniqueness of the solutions obtained at each finite regularity (pp. 336–337); and (v) the analytic case, which by Remark 1 and Remark 3 follows from the implicit function theorem in spaces of analytic functions. Remark 3 explains why the implicit function theorem cannot be applied directly in $C^r$ spaces: the derivative in $\lambda$ of $K^{>} \circ R_\lambda$ loses one derivative.

## Sources

- X. Cabré, E. Fontich and R. de la Llave, *The parameterization method for invariant manifolds II: Regularity with respect to parameters*, Indiana Univ. Math. J. 52(2) (2003), 329–360, §1, Theorem 1.1 with conditions (1.1)–(1.5), pp. 329–330, Remark 1, p. 331, and Remark 3, pp. 331–332; §2, the scaling (2.6) about a fixed $\lambda_0$ and the smallness conditions (2.7), pp. 335–336, and the proof of Theorem 1.1, pp. 336–337, which obtains $K$ on a product of a ball about each $\lambda_0$ with a neighbourhood of $0$; the quantifiers above follow that proof.
- X. Cabré, E. Fontich and R. de la Llave, *The parameterization method for invariant manifolds I: Manifolds associated to non-resonant subspaces*, Indiana Univ. Math. J. 52(2) (2003), 283–328, §1.1, the spaces $C^r(U, Y)$ with bounded derivatives and the norm (1.1), p. 287.
