# Saddle-point form of the local residue integral at a simple pole

Let $F=P/Q$ be a ratio of coprime polynomials in $d\ge2$ variables with $Q$ square-free and a fixed convergent Laurent expansion, let $u$ be a real direction of $\ell^1$ norm one with $u_d\ne0$, and let $w\in(\mathbb C^*)^d$ be a smooth, strictly [minimal](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/minimal-point-of-a-laurent-expansion.md), [nondegenerate](nondegeneracy-of-a-smooth-critical-point.md) [contributing point](contributing-smooth-minimal-points.md) in direction $u$ with $\partial_dQ(w)\ne0$. Let $t=g(z')$ be the local zero sheet of $Q$ with $g(w')=w_d$, where $z'=(z_j)_{j<d}$, let $r\in\mathbb Z^d$ with $r/\|r\|_1=u$, and write $r'=(r_j)_{j<d}$ and $\sigma=\operatorname{sgn}(r_d)$. Let $N_w$ be an angular patch containing $w'$ in the product torus of radii $(|w_j|)_{j<d}$, as in the [residue localisation at a strictly minimal pole](strictly-minimal-torus-surgery.md), carrying increasing-angle orientation and small enough that $g$ is defined and nonzero on it, and let

$$\chi_w(r)=-\sigma(2\pi i)^{1-d}\int_{N_w}(z')^{-r'}\Psi_{r_d}(z')\,d\log z',$$

where $\Psi_{r_d}(z')$ is the [residue](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md) of $F(z',t)t^{-r_d-1}$ at $t=g(z')$. Under the change of variables $z_j=w_je^{i\theta_j}$, $j<d$, which sends a neighbourhood $N'$ of $0$ in $\mathbb R^{d-1}$ onto $N_w$,

$$\chi_w(r)=\frac{\sigma}{(2\pi)^{d-1}}\,w^{-r}\int_{N'}A(\theta)\,e^{-|r_d|\,\sigma\phi_{w,u}(\theta)}\,d\theta,\qquad A(\theta)=-\frac{P(z',g(z'))}{g(z')\,\partial_dQ(z',g(z'))}\bigg|_{z'=w'e^{i\theta}},$$

where $\phi_{w,u}$ is the normalized [implicit angular phase](implicit-angular-phase.md) at $w$. In particular $A(0)=-P(w)/(w_d\,\partial_dQ(w))$.

## Depends on

- [Minimal points of a Laurent expansion](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/minimal-point-of-a-laurent-expansion.md)
- [Contributing smooth minimal points](contributing-smooth-minimal-points.md)
- [Nondegeneracy of a smooth critical point](nondegeneracy-of-a-smooth-critical-point.md)
- [Implicit angular phase](implicit-angular-phase.md)
- [Residue of a function at a point](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)
- [Residue localisation at a strictly minimal pole](strictly-minimal-torus-surgery.md)

## Proof depends on

- [Residue at a simple pole as a limit](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-at-a-simple-pole.md)
- [Residue of $f/g$ at a simple zero of $g$](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-of-a-quotient-at-a-simple-zero.md)

## Proof outline

At a simple pole the residue is $\Psi_{r_d}(z')=-g(z')^{-r_d}\Psi_1(z')$ with $\Psi_1(z')=-P(z',g(z'))/(g(z')\,\partial_dQ(z',g(z')))$. With $z_j=w_je^{i\theta_j}$, $d\log z'=i^{d-1}\,d\theta$, and $(z')^{-r'}g(z')^{-r_d}=w^{-r}e^{-|r_d|\sigma\phi_{w,u}(\theta)}$, since $r'/r_d=u'/u_d$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, authors’ PDF: [§3.2, (3.7)–(3.8), p. 80](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=80) for the simple-pole limit and [§9.1, proof of Lemma 9.18, p. 271](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=271) for the residue calculation of order $p$, used here with $p=1$.
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §9.1: (9.13) and Theorem 9.17 with (9.14), printed pp. 270–271; Lemma 9.18 with (9.15), its leading coefficient and its proof by the residue formula, printed p. 271, here with a pole of order $p=1$, when $\Psi_1$ is that leading coefficient; and the proof of Theorem 9.5, (9.16) with its amplitude $A(\theta)=\Psi_p(w^\circ e^{i\theta})$ and phase $\phi(\theta)=\operatorname{sgn}(r_d)\bigl(\log(g(w^\circ e^{i\theta})/w_d)+i(r^\circ\cdot\theta)/r_d\bigr)$, printed p. 272. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=271)
