# A sign condition on principal minors excludes Turing bifurcation

Consider the $n$-component reaction–diffusion system $\partial_t u = D \nabla^2 u + f(u)$ with diagonal diffusion matrix $D = \operatorname{diag}(D_1, \dots, D_n)$, $D_i \ge 0$, and a homogeneous equilibrium $P$, $f(P) = 0$, that is stable without diffusion: every eigenvalue of $J = J_u f(P)$ has negative real part. A Fourier mode with $|k|^2 = \mu > 0$ evolves under $J - \mu D$. Three situations are distinguished. A **neutral mode** is a $\mu > 0$ at which $J - \mu D$ has an eigenvalue on the imaginary axis: a **Turing (neutral) mode** when that eigenvalue is $0$, i.e. $\det(J - \mu D) = 0$, and a **wave (neutral) mode** when $J - \mu D$ has eigenvalues $\pm i\omega$, $\omega \ne 0$. A **crossing** is a neutral mode at which, as $\mu$ (or a parameter) varies through it, the eigenvalue passes from the open left into the open right half-plane; touching zero is not enough: for $J = \begin{pmatrix} 1 & 1 \\ -4 & -3 \end{pmatrix}$ and $D = \operatorname{diag}(1, 9)$, $\det(J - \mu D) = (1 - 3\mu)^2$ vanishes at $\mu = 1/3$ while the trace stays negative, so no eigenvalue ever becomes positive. A **growing mode** is a $\mu > 0$ at which $J - \mu D$ has an eigenvalue with positive real part; it is a **Turing instability** if that eigenvalue is real and a **wave instability** if it is nonreal. For an increasing word $(i_1 < \dots < i_k)$, $M_{i_1 \dots i_k}$ is the principal minor of $J$ on rows and columns $i_1, \dots, i_k$.

**Theorem.** If $(-1)^k M_{i_1 \dots i_k} \ge 0$ for every $k = 1, \dots, n-1$ and every increasing word $(i_1, \dots, i_k)$, then $P$ cannot undergo a Turing bifurcation, whatever the diffusion rates: for no $D \ge 0$ and no $\mu > 0$ does $J - \mu D$ have a Turing neutral mode, so no real eigenvalue reaches or crosses $0$.

## Remarks

**The source's version.** Villar-Sepúlveda and Champneys state their Theorem 1 as: "Let $P$ be a stable equilibrium point of (1) in the absence of diffusion. If $(-1)^kM_{i_1i_2\dots i_k}\ge0$ for all $k=1,2,\dots,n-1$, and each increasing word $i_1,i_2,\dots,i_k$, then $P$ will not be able to undergo Turing bifurcation when we take into account the full system (1)" (Section 2). Its proof looks for $\mu>0$ with $\det(J_uf(P)-\mu D)=0$, their (6), and concludes: "if $(-1)^kM_{i_1i_2\dots i_k}\ge0$ for all $1\le k\le n-1$ and every increasing word $i_1,i_2,\dots,i_k$, then all the coefficients in the polynomial (6) have the same sign. Therefore, there cannot exist a positive real root of (6) for any choice of diffusion constants. Thus, there is no choice of diffusion matrix $D$ such that $P$ admits a Turing bifurcation" (Section 2, proof of Theorem 1). They add that the theorem "states something only about Turing bifurcations, not considering wave instabilities" (Section 2).

## Depends on

- [Diffusion-driven instability (Turing 1952)](../turing-patterns-and-diffusion-driven-instability/turing-instability.md)

## Expansion

Expanding the determinant multilinearly in the diagonal entries,

$$\det(J - \mu D) = \sum_{S \subseteq \{1, \dots, n\}} (-\mu)^{|S|} \Bigl(\prod_{i \in S} D_i\Bigr) M_{S^c},$$

with $M_\emptyset = 1$. Multiplying by $(-1)^n$, the term for $S$ becomes $\mu^{|S|} \prod_{i \in S} D_i \cdot (-1)^{n - |S|} M_{S^c} \ge 0$, and the term $S = \emptyset$ is $(-1)^n \det J > 0$ because a stable $J$ has $(-1)^n \det J > 0$. The theorem generalizes a result of Satnoianu et al. (2000) without assuming $J$ is S-stable, and says nothing about wave instabilities.

Derived here, not stated in the source: the expansion above gives $(-1)^n \det(J - \mu D) > 0$ for every $\mu > 0$ and every $D \ge 0$, a sign and not only the absence of a positive root. And a growing mode, if one exists, arises only after a wave neutral mode: the eigenvalues of $J - \nu D$ depend continuously on $\nu$ and lie in the open left half-plane at $\nu = 0$, so if $J - \mu D$ has an eigenvalue with positive real part, then for some $0 < \nu < \mu$ an eigenvalue of $J - \nu D$ lies on the imaginary axis; it is not $0$, since $\det(J - \nu D) \ne 0$, so it is $\pm i\omega$ with $\omega \ne 0$, a wave neutral mode.

## Sources

- E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39. <https://doi.org/10.1007/s00285-023-01870-3> (PMCID: PMC9884266) Section 2, Definition 1, Lemma 4 and Theorem 1 with its proof.
