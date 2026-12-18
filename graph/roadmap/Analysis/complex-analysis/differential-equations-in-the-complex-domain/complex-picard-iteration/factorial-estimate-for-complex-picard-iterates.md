# Factorial estimate for complex Picard iterates

Keep the hypotheses of [The complex Picard operator keeps analyticity and the target disc](picard-operator-keeps-analyticity-and-the-target-disc.md): $f$ complex differentiable in $(z,w)$ on the bidisc $B=\{|z-a|<r,\ |w-b|<s\}$ with $|f|\le M$ there, $0<s'<s$, $0<\rho\le r$ and $M\rho\le s'$. Suppose moreover that $L\ge0$ satisfies

$$
|f(z,w_1)-f(z,w_2)|\le L\,|w_1-w_2|\qquad\text{whenever } |z-a|<r,\ |w_1-b|\le s',\ |w_2-b|\le s'.
$$

Let $u,v$ be holomorphic on $D_\rho=\{|z-a|<\rho\}$ with values in the closed disc $|w-b|\le s'$, and let $K^m$ be the $m$-th power of the complex Picard operator of $f$. Then for every $m\ge0$ and every $z\in D_\rho$,

$$
|K^m(u)(z)-K^m(v)(z)|\le\frac{(L\,|z-a|)^m}{m!}\,\sup_{\zeta\in D_\rho}|u(\zeta)-v(\zeta)| .
$$

The supremum is at most $2s'$.

## Depends on

- [Complex Picard operator](complex-picard-operator.md)

## Proof depends on

- [The complex Picard operator keeps analyticity and the target disc](picard-operator-keeps-analyticity-and-the-target-disc.md)

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §2.2, (2.17)–(2.19), p. 37, and the induction proving (2.29) in the proof of Theorem 2.5, pp. 40–41 (here with a constant Lipschitz bound, so that $L_1(t)=Lt$), carried to the complex domain by §4.1, p. 112, along the segment from $a$ to $z$.
