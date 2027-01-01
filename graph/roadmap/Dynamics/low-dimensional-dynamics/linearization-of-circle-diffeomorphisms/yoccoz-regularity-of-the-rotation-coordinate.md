# Small divisors in the rotation coordinate

Let $f$ be an orientation-preserving $C^k$ diffeomorphism of the circle $\mathbb R/\mathbb Z$, with $k$ an integer, whose rotation number has a real representative $\alpha$ satisfying a Diophantine condition of order $\beta\ge0$: there is $\gamma>0$ such that $|\alpha-p/q|\ge\gamma/q^{2+\beta}$ for every integer $p$ and every positive integer $q$. If $k>\max\{2,2\beta+1\}$, then $f$ is conjugate to the rotation $R_\alpha(x)=x+\alpha$ by an orientation-preserving $C^1$ diffeomorphism $h$, $h\circ f=R_\alpha\circ h$, and $h$ is of class $C^{k-1-\beta-\varepsilon}$ for every sufficiently small $\varepsilon>0$ (equivalently, for every $1\le s<k-1-\beta$ it is $C^s$). Here, for an integer $r\ge0$ and $0<\theta<1$, a map of class $C^{r+\theta}$ is a $C^r$ map whose $r$th derivative is $\theta$-Hölder.

## Expansion

- Prove that the sequence $(M_n/\alpha_n)_{n\ge1}$ is bounded, where $p_n/q_n$ for $n\ge1$ are the convergents of $\alpha$, $\alpha_n=|q_n\alpha-p_n|$, $M_n=\max_x|f^{q_n}(x)-x|$ and $m_n=\min_x|f^{q_n}(x)-x|$, the maximum and minimum over $x\in\mathbb R/\mathbb Z$ (Yoccoz, Section 7.2-7.5, pp. 345-347).
- Prove that the sequence $(\alpha_n/m_n)_{n\ge1}$ is bounded, with $\alpha_n$ and $m_n$ as above (Yoccoz, Section 7.5, p. 348).
- Prove that the iterates of $f$ are bounded in the $C^1$ topology (Yoccoz, Section 7.6, p. 348).
- Prove that if the conjugacy $h$ is of class $C^{1+\gamma_0}$ with $0\le\gamma_0<k-2-\beta$, then the iterates of $f$ are bounded in the $C^{1+\gamma_1}$ topology for every $\gamma_0<\gamma_1<g(\gamma_0)$, where $g(\gamma)=((k-2-\beta)+\gamma(1+\beta))/(2+\beta)$ (Yoccoz, Section 8, pp. 348-358).
- Prove that for real numbers $0\le\gamma_1\le\gamma_2\le\gamma_3$ with $\gamma_1<\gamma_3$ there is $C>0$, depending only on $\gamma_3$, such that $\|\varphi\|_{\gamma_2}\le C\|\varphi\|_{\gamma_1}^{(\gamma_3-\gamma_2)/(\gamma_3-\gamma_1)}\|\varphi\|_{\gamma_3}^{(\gamma_2-\gamma_1)/(\gamma_3-\gamma_1)}$ for every $C^{\gamma_3}$ function $\varphi$ on $\mathbb R/\mathbb Z$, where $\|\cdot\|_\gamma$ is the $C^\gamma$ norm of Yoccoz, Section 8.2 (used without proof in Yoccoz, Section 8.3, Proposition 3, p. 350, citing Hörmander).

## Depends on

- [Rotation number of a lift](has-rotation-number.md)
- [Diophantine numbers](is-diophantine.md), here keeping the approximation order rather than just its existence.
- [Hölder continuity](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder.md), for the classes $C^{r+\theta}$.

## Proof depends on

- [Denjoy distortion and wandering intervals](denjoy-distortion.md) supplies the topological conjugacy, not its differentiability.
- [Recovering the top derivative in the bounded-iterate conjugacy criterion](recovering-the-top-derivative-in-the-bounded-iterate-conjugacy-criterion.md)
- [Comparison of return displacements at consecutive convergents](return-displacement-consecutive-convergents.md)
- [Bounds on return displacements at consecutive convergents](return-displacement-bounds-consecutive-convergents.md)

## Sources

- Jean-Christophe Yoccoz, [*Conjugaison différentiable des difféomorphismes du cercle dont le nombre de rotation vérifie une condition diophantienne*](https://www.numdam.org/item/ASENS_1984_4_17_3_333_0/), Ann. Sci. ÉNS (4) 17 (1984), 333–359: the Diophantine condition of order $\beta$, p. 334; the theorem and its corollary, p. 335; the plan of the proof, §1, pp. 335–337, with the $C^1$ conjugacy in §7 and the higher regularity, by Hadamard's interpolation inequalities, in §8.
- Frédéric Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf#page=44), lecture notes, Université Paris-Saclay, 2022–2023, §2.3, pp. 44–45: Theorem 2.9 states the result in this form, with the classes $C^{r+\theta}$, and refers to Yoccoz's paper for its proof.
- M. R. Herman, [*Sur la conjugaison différentiable des difféomorphismes du cercle à des rotations*](https://www.numdam.org/item/PMIHES_1979__49__5_0/), Publ. Math. IHÉS 49 (1979), Chapter IV, the bounded-iterates criterion cited in Yoccoz’s §1, p. 335.
