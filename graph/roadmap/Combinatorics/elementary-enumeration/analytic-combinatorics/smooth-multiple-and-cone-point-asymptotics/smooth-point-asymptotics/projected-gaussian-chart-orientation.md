# Orientation of a projected linear Gaussian chart

Let $S(z)=z_1^2+\cdots+z_m^2$ on $\mathbb C^m$, let $W=\{z\in\mathbb C^m:\operatorname{Re}S(z)>0\}$ and let $\pi:\mathbb C^m\to\mathbb R^m$, $\pi(z)=\operatorname{Re}z$. Let $\alpha\in\mathrm{GL}_m(\mathbb C)$ map $\mathbb R^m\setminus\{0\}$ into $W$, and let $M=\alpha^{\mathsf T}\alpha$ be the matrix of the quadratic form $S\circ\alpha$.

**Lemma.** The linear map $\pi\circ\alpha$ preserves the orientation of $\mathbb R^m$ if and only if $\det\alpha$ is the product of the principal square roots of the eigenvalues of $M$, rather than its negative.

## Depends on

None.

## Proof depends on

None.

## Proof outline

For real $\alpha$ the eigenvalues of $M$ are positive and $\pi$ is the identity on $\mathbb R^m$, so the claim says that $\alpha$ preserves orientation exactly when $\det\alpha>0$. In general the source deforms $\alpha$ through $\pi_t\circ\alpha$, where $\pi_t(z)=\operatorname{Re}z+(1-t)\,i\operatorname{Im}z$. This map is not complex-linear for $t>0$, but on $\mathbb R^m$ it agrees with the complex matrix $\alpha_t=\operatorname{Re}\alpha+(1-t)\,i\operatorname{Im}\alpha$, whose real and imaginary parts are taken entrywise. Each $M_t=\alpha_t^{\mathsf T}\alpha_t$ has eigenvalues with nonnegative real parts, the product of the principal square roots of the eigenvalues is continuous on the nonsingular matrices with no negative real eigenvalue, and $\det\alpha_t$ is continuous in $t$; so the agreement at $t=1$ persists to $t=0$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024. Page numbers follow the linked authors' PDF. §5.3, Lemma 5.10 and its proof, printed p. 141. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=141).
