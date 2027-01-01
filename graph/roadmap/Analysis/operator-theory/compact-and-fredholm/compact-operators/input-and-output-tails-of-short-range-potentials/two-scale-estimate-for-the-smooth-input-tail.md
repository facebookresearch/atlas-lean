# Two-scale estimate for the smooth input tail

Let $H_0=-\Delta$ on $H^2(\mathbb R^n)$ in complex $L^2(\mathbb R^n)$, $n\ge 1$. Let $V$ be a real potential multiplier with $D(H_0)\subseteq D(V)$ and relative $H_0$-bound less than one. Fix $z\in\rho(H_0)$ and put $R_0(z)=(H_0-zI)^{-1}$.

Take a smooth $\phi:\mathbb R^n\to[0,1]$ equal to zero on $|x|\le 1/2$ and to one on $|x|\ge 1$. For $s>0$ write $\phi_s$ for multiplication by $\phi(x/s)$ and use the operator norms

$$
\widetilde h_1(s;z)=\|V R_0(z)\phi_s\|,\qquad
\widetilde h_2(s;z)=\|\phi_s V R_0(z)\|.
$$

There are constants $A,B\ge 0$, independent of $r$, such that for every $r\ge 2$,

$$
\widetilde h_1(r;z)\le \widetilde h_2(r;z)
+\frac{A}{r}\,\widetilde h_2(r/2;z)
+\frac{B}{r^2}\,\widetilde h_1(r/4;z).
$$

## Depends on

- [Smooth exterior resolvent tails](smooth-exterior-resolvent-tails.md)
- [Relative operator bound](../relative-bounds-and-compact-resolvent-products/relative-operator-bound.md)

## Proof depends on

- [Commutator estimate for smooth resolvent tails](commutator-estimate-for-smooth-resolvent-tails.md): apply the estimate first at $r$ and then to the input tail at $r/2$. The lower endpoint $2$ keeps both applications in the range of the estimate.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=301), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §12.3, proof of Lemma 12.7, penultimate display on p. 289. The two error terms are stated here with separate constants, without specifying a relation between them. For the hypotheses see §6.1, (6.1), p. 157 and §7.3, (7.31), p. 198.
