# Smooth cutoffs bracket the exterior resolvent tails

**Lemma (Teschl, proof of Lemma 12.7, §12.3, p. 289).** Let $H_0=-\Delta$ on complex $L^2(\mathbb R^n)$ with domain $H^2(\mathbb R^n)$, let $z$ belong to its resolvent set $\rho(H_0)$, and put $T=V(H_0-zI)^{-1}$, where $I$ is the identity and $V$ is a real potential multiplier relatively bounded with respect to $H_0$ with bound less than one. Write $\chi_r=\mathbf 1_{\{|x|\ge r\}}$. Take a smooth function $\phi:\mathbb R^n\to[0,1]$ that vanishes for $|x|\le 1/2$ and equals one for $|x|\ge1$, and put $\phi_r(x)=\phi(x/r)$ for $r>0$. Regard the cutoffs as multiplication operators and use operator norms on $L^2$. Define $h_1(r)=\|T\chi_r\|$, $h_2(r)=\|\chi_rT\|$, $\widetilde h_1(r)=\|T\phi_r\|$, and $\widetilde h_2(r)=\|\phi_rT\|$. For $j=1,2$ and $r>0$,

$$
h_j(r)\le\widetilde h_j(r)\le h_j(r/2).
$$

Consequently, $h_j$ is integrable on $[0,\infty)$ exactly when $\widetilde h_j$ is integrable on $[1,\infty)$.

**Proof.** Multiplication by $\chi_r$ or $\phi_r$ has norm at most one. The identities $\chi_r\phi_r=\chi_r$ and $\chi_{r/2}\phi_r=\phi_r$ give the two inequalities by factoring on the same side of $T$ as the cutoff. The sharp norms are nonincreasing by nesting of the exterior projections. The smooth norms are continuous for positive radii: on any compact interval of positive radii, the cutoffs are all one outside a common ball and vary uniformly continuously with the radius inside that ball. All four norms are bounded by $\|T\|$, which is finite by relative boundedness. Integrate the inequalities over $[1,\infty)$ and change variables on the upper bound; the bounded interval near zero does not affect integrability.

## Depends on

- [Short-range condition from exterior resolvent tails](short-range-condition-from-exterior-resolvent-tails.md)

## Proof depends on

- [Almost everywhere bound for a multiplication operator](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-apply-le-of-ae-bound.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=301), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.3, p. 289, (12.29)–(12.30) and the opening cutoff comparison in the proof of Lemma 12.7.
