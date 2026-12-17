# Saddle-node bifurcation points as nondegenerate zeros of the extended system

For a parameter-dependent equation $F(\lambda, u) = 0$ between Banach spaces whose linearization is Fredholm of index zero, a simple saddle-node (fold) bifurcation point with kernel vector $\varphi_0$ is exactly a nondegenerate zero of the extended system that adds the kernel equation $D_u F(\lambda, u)[v] = 0$ and a normalization $\ell(v) = 1$. This turns the verification of a fold into the enclosure of an isolated zero, to which Newton–Kantorovich-type methods apply.

**Setting.** Let $X$ and $Y$ be real Banach spaces, let $F : \mathbb{R} \times X \to Y$ be of class $C^\infty$ in the sense of [Fréchet derivatives](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) (the source asks for sufficient smoothness), and let $(\lambda_0, u_0)$ satisfy $F(\lambda_0, u_0) = 0$ with $L := D_u F(\lambda_0, u_0) \in L(X, Y)$ Fredholm of index zero, that is, $L$ has closed range and its kernel $N(L)$ and cokernel $Y / R(L)$ are finite-dimensional of equal dimension (**Assumption 2.1**). **Assumption 2.2** asks in addition that $L$ have a one-dimensional kernel, $N(L) = \operatorname{span}[\varphi_0]$; then its range is $R(L) = N(\psi_0^*)$ for some nonzero $\psi_0^* \in Y^*$. Fix closed complements $X = N(L) \oplus \tilde{X}$ and $Y = \tilde{Y} \oplus R(L)$, and let $Q : X \to X$ be the projection onto $N(L)$ along $\tilde{X}$. The **nondegeneracy conditions** are

$$
\psi_0^* \, D_\lambda F(\lambda_0, u_0) \ne 0 \qquad \text{and} \qquad \psi_0^* \, D_{uu} F(\lambda_0, u_0)[\varphi_0, \varphi_0] \ne 0 .
$$

**(a) Fold under the nondegeneracy conditions (Lessard–Sander–Wanner, Proposition 2.9).** Under Assumption 2.2 and both nondegeneracy conditions, there are a neighbourhood $\mathcal{N}$ of $(\lambda_0, u_0)$ in $\mathbb{R} \times X$, an $\varepsilon > 0$ and smooth functions $h : (-\varepsilon, \varepsilon) \to \mathbb{R}$ and $u : (-\varepsilon, \varepsilon) \to X$ with $h(0) = 0$, $u(0) = u_0$ and fold coordinate $Q(u(\alpha) - u_0) = \alpha\varphi_0$ such that the zeros of $F$ in $\mathcal{N}$ are exactly the points $(\lambda_0 + h(\alpha), u(\alpha))$, and

$$
h'(0) = 0, \qquad h''(0) = -\frac{\psi_0^* \, D_{uu} F(\lambda_0, u_0)[\varphi_0, \varphi_0]}{\psi_0^* \, D_\lambda F(\lambda_0, u_0)} \ne 0 .
$$

Thus the branch folds at $(\lambda_0, u_0)$: if the ratio $\psi_0^* D_{uu} F(\lambda_0, u_0)[\varphi_0, \varphi_0] / \psi_0^* D_\lambda F(\lambda_0, u_0)$ is positive, the nearby zeros other than $(\lambda_0, u_0)$ have $\lambda < \lambda_0$, and if it is negative they have $\lambda > \lambda_0$.

**(b) Extended-system characterization (Lessard–Sander–Wanner, Theorem 2.10).** For $\ell \in X^*$ define

$$
\mathcal{F} : \mathbb{R} \times X \times X \to \mathbb{R} \times Y \times Y, \qquad \mathcal{F}(\lambda, u, v) := \bigl(\ell(v) - 1,\ F(\lambda, u),\ D_u F(\lambda, u)[v]\bigr).
$$

Under Assumption 2.1:

1. if Assumption 2.2 and both nondegeneracy conditions hold and $\ell(\varphi_0) = 1$, then $D_{(\lambda, u, v)} \mathcal{F}(\lambda_0, u_0, \varphi_0)$ is a bijection of $\mathbb{R} \times X \times X$ onto $\mathbb{R} \times Y \times Y$, so $(\lambda_0, u_0, \varphi_0)$ is an isolated nondegenerate zero of $\mathcal{F}$;
2. conversely, if $\mathcal{F}(\lambda_0, u_0, \varphi_0) = (0, 0, 0)$ for some $\ell \in X^*$ and $\varphi_0 \in X$, and $D_{(\lambda, u, v)} \mathcal{F}(\lambda_0, u_0, \varphi_0)$ is invertible, then Assumption 2.2 holds with $N(L) = \operatorname{span}[\varphi_0]$ and both nondegeneracy conditions hold, so (a) applies.

Hence it suffices to enclose a nondegenerate zero of $\mathcal{F}$; the nondegeneracy conditions need not be checked separately. In $X = Y = \mathbb{R}^n$ the Fredholm assumption is automatic, and $\psi_0^*$ is a nonzero vector spanning the kernel of $L^{\mathsf{T}}$.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Implicit function theorem on open product neighbourhoods](../../not-yet-classified/exists-unique-implicit-graph.md)

## Sources

- J.-P. Lessard, E. Sander, and T. Wanner, *Rigorous continuation of bifurcation points in the diblock copolymer equation*, J. Comput. Dyn. 4(1&2) (2017), 71–118, Section 2.1, Assumptions 2.1 and 2.2 and Proposition 2.3 (Lyapunov–Schmidt reduction), and Section 2.2, (8)–(12), Proposition 2.9 and Theorem 2.10 with their proofs, [DOI:10.3934/jcd.2017003](https://doi.org/10.3934/jcd.2017003). Numbering follows the authors' version of the article.
- J.-P. Lessard, *Rigorous verification of saddle-node bifurcations in ODEs*, Indag. Math. (N.S.) 27(4) (2016), 1013–1026, Section 4, (4.1)–(4.5), Lemma 4 and Algorithm 5, for the finite-dimensional extended system with normalization $\|v\|_2 = 1$ and the check of the two conditions through a vector spanning the kernel of $L^{\mathsf{T}}$, [DOI:10.1016/j.indag.2016.06.012](https://doi.org/10.1016/j.indag.2016.06.012). Numbering follows the author's version of the article.
