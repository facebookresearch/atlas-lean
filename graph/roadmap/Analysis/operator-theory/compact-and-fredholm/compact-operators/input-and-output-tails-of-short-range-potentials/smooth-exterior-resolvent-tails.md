# Smooth exterior resolvent tails

Let $n\ge 1$ and let $H_0=-\Delta$ on complex $L^2(\mathbb R^n)$ with domain $H^2(\mathbb R^n)$. For a real measurable function $v$ let $Vu=vu$ on $D(V)=\{u\in L^2:vu\in L^2\}$. Assume $D(H_0)\subseteq D(V)$ and

$$
\|Vu\|_2\le a\|H_0u\|_2+b\|u\|_2\qquad (u\in D(H_0))
$$

for some $0\le a<1$ and $b\ge 0$. Write $R_0(z)=(H_0-zI)^{-1}$ for $z\in\rho(H_0)$.

Choose a smooth function $\phi:\mathbb R^n\to[0,1]$ that vanishes for $|x|\le 1/2$ and equals one for $|x|\ge 1$. For a positive scale $s$, let $\phi_s$ act by multiplication by $x\mapsto\phi(x/s)$. The smooth input and output tails are the operator norms

$$
\widetilde h_1(s;z)=\|V R_0(z)\phi_s\|,\qquad
\widetilde h_2(s;z)=\|\phi_s V R_0(z)\|.
$$

The integrability test uses $s\ge 1$; the same notation at smaller positive scales gives meaning to the half and quarter radii in the cutoff estimates.

## Depends on

- [Short-range condition from exterior resolvent tails](short-range-condition-from-exterior-resolvent-tails.md)
- [Relative operator bound](../relative-bounds-and-compact-resolvent-products/relative-operator-bound.md)
- [Smooth functions](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/smooth-functions.md)
- [Multiplication operator on $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Bounded linear operator and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Domain and resolvent tests for relative boundedness](../relative-bounds-and-compact-resolvent-products/domain-and-resolvent-tests-for-relative-boundedness.md): boundedness of $V R_0(z)$.
- [Almost everywhere bound for a multiplication operator](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-apply-le-of-ae-bound.md): use the bound one for the cutoff.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=301), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §12.3, (12.29)–(12.30) and the definition and rescalings in the proof of Lemma 12.7, p. 289. For the multiplier and operator conventions see §2.2, (2.22)–(2.27) and the real-valued case, pp. 68–69; §2.4, (2.69)–(2.71), p. 83; §6.1, (6.1) and Lemma 6.2, pp. 157–158; §7.3, (7.31), p. 198; §10.1, (10.1) and the sentence following it, p. 257.
