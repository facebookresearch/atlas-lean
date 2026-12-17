# Local curvature and smoothness imply Wirtinger flow regularity

Let $n,m\ge 1$ be integers, let $x\in\mathbb C^n$ have Euclidean norm one, and use the quadratic-loss Wirtinger flow objective $f$ with sensing vectors $a_r\in\mathbb C^n$ and measurements $y_r=|a_r^*x|^2$ for $1\le r\le m$. Here $^*$ is conjugate transpose and $\nabla f$ is the Wirtinger gradient. Fix $\alpha,\beta,\varepsilon>0$ and $0\le\delta<1$. For each $z\in\mathbb C^n$, fix a minimizing phase $\omega_z$ of modulus one for $\|z-\omega_z x\|_2$, put $e_z=z-\omega_z x$, and write

$$
Q(z)=\frac{1-\delta}{4}\|e_z\|_2^2+\frac1{10m}\sum_{r=1}^m |a_r^*e_z|^4.
$$

Suppose both inequalities

$$
\Re(e_z^*\nabla f(z))\ge \alpha^{-1}\|e_z\|_2^2+Q(z),
\qquad \|\nabla f(z)\|_2^2\le\beta Q(z)
$$

hold for every $z$ such that $\|e_z\|_2\le\varepsilon$. Then $f$ satisfies the regularity condition $\mathrm{RC}(\alpha,\beta,\varepsilon)$ on that basin with the same phase choices.

## Depends on

- [Wirtinger flow objective and complex gradient](wirtinger-flow-objective-and-gradient.md)
- [Wirtinger flow regularity condition and deterministic linear convergence](wirtinger-flow-regularity-condition.md)

## Proof depends on

None.

## Sources

- E. J. Candès, X. Li, and M. Soltanolkotabi, “Phase retrieval via Wirtinger flow: Theory and algorithms,” IEEE Trans. Inform. Theory 61 (2015), 1985–2007, doi:10.1109/TIT.2015.2399924, arXiv:1407.1065v3, §7.5, Conditions 7.11–7.12 and equations (7.12)–(7.14).
