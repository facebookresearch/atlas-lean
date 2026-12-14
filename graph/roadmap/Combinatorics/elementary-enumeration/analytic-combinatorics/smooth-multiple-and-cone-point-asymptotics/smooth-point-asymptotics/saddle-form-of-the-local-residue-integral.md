# Saddle-point form of the local residue integral at a simple pole

Let $F=P/Q$ be a ratio of coprime polynomials in $d\ge2$ variables with $Q$ square-free, and let $w\in(\mathbb C^*)^d$ be a smooth point of $\{Q=0\}$ with $\partial_dQ(w)\ne0$. Let $t=g(z')$ be the local zero sheet of $Q$ with $g(w')=w_d$, where $z'=(z_j)_{j<d}$, let $r\in\mathbb Z^d$ with $r_d\ne0$, write $u=r/\|r\|_1$, $r'=(r_j)_{j<d}$ and $\sigma=\operatorname{sgn}(r_d)$, and let $N_w$ be an angular patch containing $w'$ in the product torus of radii $(|w_j|)_{j<d}$, carrying increasing-angle orientation, on which $g$ is defined and nonzero. Let

$$\chi_w(r)=-\sigma(2\pi i)^{1-d}\int_{N_w}(z')^{-r'}\Psi_{r_d}(z')\,d\log z',$$

where $\Psi_{r_d}(z')$ is the [residue](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem/residue.md) of $F(z',t)t^{-r_d-1}$ at $t=g(z')$, as in the [residue localisation at a strictly minimal pole](strictly-minimal-torus-surgery.md). Under the change of variables $z_j=w_je^{i\theta_j}$, $j<d$, which sends a neighbourhood $N'$ of $0$ in $\mathbb R^{d-1}$ onto $N_w$,

$$\chi_w(r)=\frac{\sigma}{(2\pi)^{d-1}}\,w^{-r}\int_{N'}A(\theta)\,e^{-|r_d|\,\sigma\phi_{w,u}(\theta)}\,d\theta,\qquad A(\theta)=-\frac{P(z',g(z'))}{g(z')\,\partial_dQ(z',g(z'))}\bigg|_{z'=w'e^{i\theta}},$$

where $\phi_{w,u}$ is the normalized [implicit angular phase](implicit-angular-phase.md) at $w$. In particular $A(0)=-P(w)/(w_d\,\partial_dQ(w))$.

## Depends on

- [Implicit angular phase](implicit-angular-phase.md)
- [Residue of a function at a point](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem/residue.md)
- [Residue localisation at a strictly minimal pole](strictly-minimal-torus-surgery.md)

## Proof depends on

None.

## Proof outline

At a simple pole the residue is $\Psi_{r_d}(z')=-g(z')^{-r_d}\Psi_1(z')$ with $\Psi_1(z')=-P(z',g(z'))/(g(z')\,\partial_dQ(z',g(z')))$. With $z_j=w_je^{i\theta_j}$, $d\log z'=i^{d-1}\,d\theta$, and $(z')^{-r'}g(z')^{-r_d}=w^{-r}e^{-|r_d|\sigma\phi_{w,u}(\theta)}$, since $r'/r_d=u'/u_d$.

## Expansion

A good expansion adds a page for the residue of a function with a simple pole at $a$ as the limit of $(t-a)f(t)$ as $t\to a$, and links it under `## Proof depends on`.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §9.1: (9.13) and Theorem 9.17 with (9.14), printed pp. 270–271; Lemma 9.18 with (9.15) and its proof by the residue formula, printed p. 271, here with a pole of order $p=1$; and the proof of Theorem 9.5, (9.16) with its amplitude $A(\theta)=\Psi_p(w^\circ e^{i\theta})$ and phase $\phi(\theta)=\operatorname{sgn}(r_d)\bigl(\log(g(w^\circ e^{i\theta})/w_d)+i(r^\circ\cdot\theta)/r_d\bigr)$, printed p. 272. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=271)
