# Complex Picard iterates converge where the field is Lipschitz

Let $a,b\in\mathbb C$, let $r,s>0$, and let $f$ be complex differentiable, as a function of $(z,w)$, on the bidisc $B=\{|z-a|<r,\ |w-b|<s\}$, with $|f|\le M$ on $B$. Let $0<s'<s$ and suppose $L\ge0$ satisfies $|f(z,w_1)-f(z,w_2)|\le L|w_1-w_2|$ whenever $|z-a|<r$, $|w_1-b|\le s'$ and $|w_2-b|\le s'$. On the disc

$$
D=\{z: |z-a|<r,\ M|z-a|<s'\}
$$

the Picard iterates $v_0\equiv b$, $v_{m+1}=K(v_m)$ of the complex Picard operator $K$ of $f$ are defined and holomorphic and converge uniformly to a holomorphic function $w$ with $|w(z)-b|\le s'$. This $w$ satisfies $w(a)=b$ and $w'(z)=f(z,w(z))$ on $D$, and it is the only holomorphic function on $D$ with values in the closed disc $|w-b|\le s'$ that does.

## Depends on

- [Complex Picard operator](complex-picard-operator.md)
- [Analytic initial-value problem in the complex domain](../analytic-initial-value-problem.md)

## Proof depends on

- [Integral equation of an analytic initial-value problem on a disc](integral-equation-on-a-disc.md)
- [The complex Picard operator keeps analyticity and the target disc](picard-operator-keeps-analyticity-and-the-target-disc.md)
- [Factorial estimate for complex Picard iterates](factorial-estimate-for-complex-picard-iterates.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../cauchy-theory/locally-uniform-limit-of-holomorphic.md)

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §2.3, Theorem 2.5, (2.27)–(2.29), pp. 40–41 (the iterates converge to the unique solution under a Lipschitz bound in the second argument), carried to the complex domain by §4.1, pp. 112–113, where the sup norm on a disc and the Weierstraß convergence theorem keep the limit analytic.
