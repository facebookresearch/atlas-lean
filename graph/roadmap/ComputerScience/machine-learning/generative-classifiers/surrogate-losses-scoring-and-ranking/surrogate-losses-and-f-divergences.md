# Correspondence between surrogate losses and f-divergences

Each finite margin surrogate loss induces an f-divergence through its optimal risk under a quantizer, and two such losses are universally equivalent exactly when their divergences agree up to affine terms.

**Theorem (Nguyen–Wainwright–Jordan).** Let $Y\in\{-1,1\}$ with $\mathbb P(Y=1)=p\in(0,1)$, let $X$ take values in a measurable space, and let $Q$ range over quantizers $Z=Q(X)$ with values in a finite set $\mathcal Z$. Write $\mu(z)=\mathbb P(Z=z,Y=1)$ and $\pi(z)=\mathbb P(Z=z,Y=-1)$. Let $\phi:\mathbb R\to[0,\infty)$ be a finite-valued margin loss, let $R_\phi(Q)=\inf_\gamma\mathbb E\,\phi(Y\gamma(Z))$ (infimum over real-valued $\gamma$ on $\mathcal Z$), and define

$$
f_\phi(u)=-\inf_{\alpha\in\mathbb R}\big(\phi(\alpha)\,u+\phi(-\alpha)\big),\qquad u\in[0,\infty).
$$

1. (exact risk identity) $f_\phi$ is finite, convex and continuous on $[0,\infty)$ (the infimum of a family of affine functions of $u$ with nonnegative coefficients is concave, finite and upper semicontinuous, and a finite concave function on $[0,\infty)$ that is upper semicontinuous is continuous), it satisfies $f_\phi(u)=u\,f_\phi(1/u)$ for $u>0$ and $f_\phi\le0$, and for every $Q$

$$
R_\phi(Q)=-I_{f_\phi}(\mu,\pi),\qquad I_f(\mu,\pi)=\sum_{z:\pi(z)>0}\pi(z)f\Big(\frac{\mu(z)}{\pi(z)}\Big)+\sum_{z:\pi(z)=0}\mu(z)\,f'_\infty,
$$

where $f'_\infty=\lim_{u\to\infty}f_\phi(u)/u$ is the recession slope, which by the symmetry equals $f_\phi(0)=-\inf_\alpha\phi(\alpha)$, so a cell with $\pi(z)=0$ contributes $-\mu(z)\inf_\alpha\phi(\alpha)$ to the divergence $I_{f_\phi}$; its optimal conditional risk is the negation, $+\mu(z)\inf_\alpha\phi(\alpha)$.
2. (universal equivalence) Two finite margin losses $\phi_1,\phi_2$ induce the same ordering of all quantizers for all distributions iff $f_{\phi_1}(u)=a f_{\phi_2}(u)+bu+c$ for constants $a>0$ and $b,c\in\mathbb R$; affine terms change $I_f$ only by the constant $bp+c(1-p)$.

The source also characterizes which convex functions arise as $f_\phi$ for its admissible class of margin losses; that converse is not restated here.

## Expansion


Optimize $\gamma(z)$ cell by cell: on a cell with $\pi(z)>0$ the conditional risk is $\pi(z)\inf_\alpha(\phi(\alpha)\mu(z)/\pi(z)+\phi(-\alpha))=-\pi(z)f_\phi(\mu(z)/\pi(z))$, and on a cell with $\pi(z)=0$ it is $\mu(z)\inf_\alpha\phi(\alpha)$; this gives the identity. Substituting $\alpha\to-\alpha$ gives the symmetry, and finiteness of $\phi$ gives finiteness and continuity of $f_\phi$ on $[0,\infty)$. For universal equivalence, compare orderings on two-cell quantizers and use positive homogeneity of the perspective to identify the functions up to affine terms.

The [hinge and zero-one generators](hinge-and-zero-one-divergence-generators.md) illustrate equivalence by positive rescaling. The hinge generator has an explicit [reflected convex conjugate](hinge-divergence-reflected-conjugate.md) and is also realized by a [nonconvex margin loss](nonconvex-loss-with-hinge-divergence.md). These are examples; the general cellwise identity, symmetry, continuity, and both directions of universal equivalence remain to be expanded.

## Depends on

- [The I-divergence is the f-divergence of $t \log t$](../../../../InformationTheory/information-inequalities/f-divergences/i-divergence-as-an-f-divergence.md)
- [Classification-calibrated loss](../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)

## Proof depends on

- [The I-divergence is the f-divergence of $t \log t$](../../../../InformationTheory/information-inequalities/f-divergences/i-divergence-as-an-f-divergence.md)
- [Classification-calibrated loss](../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)
- [Optimal conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/opt-risk.md)

## Sources

- X. Nguyen, M. J. Wainwright and M. I. Jordan, *On surrogate loss functions and f-divergences*, Annals of Statistics 37(2) (2009), Sections 2–4 (correspondence and universal equivalence theorems). <https://doi.org/10.1214/08-AOS595>
