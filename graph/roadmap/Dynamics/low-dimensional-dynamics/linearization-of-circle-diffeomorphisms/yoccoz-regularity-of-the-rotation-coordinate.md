# Small divisors in the rotation coordinate

Let $f$ be an orientation-preserving $C^k$ diffeomorphism of $\mathbb R/\mathbb Z$, with $k$ an integer. Suppose its rotation number has a real representative $\alpha$ for which there are $\beta\ge 0$ and $\gamma>0$ such that $|\alpha-p/q|\ge\gamma/q^{2+\beta}$ for every integer $p$ and every positive integer $q$. If $k>\max\{2,2\beta+1\}$, there is an orientation-preserving $C^1$ diffeomorphism $h$ with $h\circ f=R_\alpha\circ h$, where $R_\alpha(x)=x+\alpha$. The same $h$ has every regularity strictly below $k-1-\beta$: in particular it is $C^s$ for every $1\le s<k-1-\beta$. For $s=r+\theta$ with $r$ an integer and $0<\theta<1$, this means that the $r$th derivative of a lift is $\theta$-Hölder. No closeness of $f$ to the rotation is assumed.

## Expansion

- **Which coordinate?** Since $k\ge3$ and $\alpha$ is irrational, Denjoy's theorem already gives a topological conjugacy. Fix its value at one point. Two conjugacies to the same irrational rotation differ by a target rotation: their quotient commutes with $R_\alpha$ and agrees with a translation on a dense orbit. Regularity therefore concerns this one normalised coordinate, not a new choice for each exponent.
- **Where the divisor enters.** To first order at a rotation, write a perturbed lift as $x+\alpha+t\varphi(x)$ and its change of coordinates as $x+t u(x)$. Comparing the coefficients of $t$ in the conjugacy equation gives $u-u\circ R_\alpha=\varphi$. The mean of $\varphi$ must vanish. At frequency $n\ne0$ the equation reads $(1-e^{2\pi i n\alpha})\widehat u(n)=\widehat\varphi(n)$. Writing $\|y\|_{\mathbb Z}$ for the distance to the nearest integer, the divisor has modulus $2|\sin(\pi n\alpha)|\ge4\|n\alpha\|_{\mathbb Z}\ge4\gamma|n|^{-(1+\beta)}$. Division thus costs at most a polynomial factor on each mode. Smooth zero-mean data have rapidly decreasing coefficients and give a smooth solution, unique after its mean is fixed.
- **What can fail without that bound?** For a Liouville angle choose increasing $n_j\ge2^j$ with $|1-e^{2\pi i n_j\alpha}|<n_j^{-j}$. Give $\varphi$ the coefficient $1-e^{2\pi i n_j\alpha}$ at $n_j$, its complex conjugate at $-n_j$, and zero elsewhere. Each differentiated Fourier series converges absolutely, so the real forcing is smooth and has mean zero. Yet any continuous solution would have $\widehat u(n_j)=1$ for every $j$, contrary to Riemann–Lebesgue. This is an obstruction for the **linear equation**, not a construction of a nonlinear circle diffeomorphism.
- **What the nonlinear theorem adds.** Dividing Fourier coefficients does not linearise an arbitrary $f$. Yoccoz controls the iterates at continued-fraction return times, obtains a $C^1$ conjugacy, then improves its regularity by derivative estimates and interpolation. The finite-order conclusion is often written $C^{k-1-\beta-\varepsilon}$ for every $\varepsilon>0$ (in the range of the regularity scale). It does not assert the endpoint $C^{k-1-\beta}$. For example, an order-zero bound and $k=3$ give $C^{1+\theta}$ for each $0<\theta<1$, not a guarantee of $C^2$.
- **Why the quantifier over maps matters.** With $f$ smooth one can take $k$ arbitrarily large. Herman's necessity result and Yoccoz's sufficiency say that *every* smooth circle diffeomorphism of a fixed irrational angle is smoothly conjugate to its rotation exactly for Diophantine angles. For a Liouville angle the rotation itself is still analytically conjugate to itself. Asking instead about every **real-analytic** diffeomorphism of that angle is a different question: its domain is smaller than the class of all smooth diffeomorphisms.

## Depends on

- [Rotation number of a lift](has-rotation-number.md)
- [Diophantine numbers](is-diophantine.md), here keeping the approximation order rather than just its existence.
- [Hölder continuity](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder.md), applied to the highest derivative of a lift.

## Proof depends on

- [Denjoy distortion and wandering intervals](denjoy-distortion.md) supplies the topological conjugacy, not its differentiability.
- [Riemann–Lebesgue for continuous functions](../../../Analysis/harmonic-analysis/fourier-series/riemann-lebesgue-lemma/tendsto-fourier-coeff-cofinite-of-contin.md) rules out the proposed continuous solution in the Liouville example.

## Sources

- Jean-Christophe Yoccoz, [*Conjugaison différentiable des difféomorphismes du cercle dont le nombre de rotation vérifie une condition diophantienne*](https://www.numdam.org/item/ASENS_1984_4_17_3_333_0/), Ann. Sci. ÉNS 17 (1984), 333–359: theorem and corollary on p. 335, proof plan pp. 335–337 and higher regularity in §8. The global theorem is not a perturbative Fourier-series argument.
- Michael R. Herman, [*Sur la conjugaison différentiable des difféomorphismes du cercle à des rotations*](https://www.numdam.org/item/PMIHES_1979__49__5_0/), Publ. Math. IHÉS 49 (1979), 5–233: XI §4 on exceptional smooth maps and XIII §4.7, p. 188, on smooth forcing at a Liouville angle. The latter uses the finite-difference operator, not the nonlinear conjugacy equation.
- Frédéric Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf#page=44), Orsay M2, 2022–23, §2.3, pp. 44–45. Theorem 2.9 refers to Yoccoz's paper for its proof.
