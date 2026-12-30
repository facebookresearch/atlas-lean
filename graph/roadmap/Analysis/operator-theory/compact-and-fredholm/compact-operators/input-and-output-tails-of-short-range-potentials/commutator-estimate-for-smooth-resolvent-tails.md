# Commutator estimate for smooth resolvent tails

On complex $L^2(\mathbb R^n)$, $n\ge 1$, let $H_0=-\Delta$ with domain $H^2(\mathbb R^n)$. Let $V$ be a real potential multiplier with $D(H_0)\subseteq D(V)$ and relative $H_0$-bound less than one. Fix $z\in\rho(H_0)$ and write $R_0(z)=(H_0-zI)^{-1}$.

Let $\phi:\mathbb R^n\to[0,1]$ be smooth, zero for $|x|\le 1/2$ and one for $|x|\ge 1$. For $s>0$ let $\phi_s$ multiply by $\phi(x/s)$ and set

$$
\widetilde h_1(s;z)=\|V R_0(z)\phi_s\|,\qquad
\widetilde h_2(s;z)=\|\phi_s V R_0(z)\|
$$

in the operator norm. There is a constant $C\ge 0$, independent of $r$, such that for every $r\ge 1$,

$$
\left|\widetilde h_1(r;z)-\widetilde h_2(r;z)\right|
\le \frac{C}{r}\,\widetilde h_1(r/2;z).
$$

## Depends on

- [Smooth exterior resolvent tails](smooth-exterior-resolvent-tails.md)
- [Relative operator bound](../relative-bounds-and-compact-resolvent-products/relative-operator-bound.md)

## Proof depends on

- [Multi-index Leibniz rule for a smooth compactly supported factor](../../../../distributions/distributional-derivatives/higher-order-sobolev-differentiation/multi-index-leibniz-rule-for-a-smooth-compactly-supported-factor.md): use $1-\phi_r$ as the compactly supported factor, on the real and imaginary parts separately, for the Laplacian commutator in Lemma 12.7.
- [Fourier realization of the negative Laplacian](../../../integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): use the Fourier description of the free resolvent for the first derivatives in the commutator.
- [Almost everywhere bound for a multiplication operator](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-apply-le-of-ae-bound.md): bound the cutoff multipliers in Lemma 12.7.
- [Submultiplicativity of the operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=301), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §12.3, proof of Lemma 12.7, the resolvent commutator, cutoff derivative bounds and ensuing absolute-difference estimate, p. 289; §6.1, (6.1), p. 157; §§7.2–7.3, (7.21)–(7.23) and (7.31)–(7.32), pp. 195, 198.
