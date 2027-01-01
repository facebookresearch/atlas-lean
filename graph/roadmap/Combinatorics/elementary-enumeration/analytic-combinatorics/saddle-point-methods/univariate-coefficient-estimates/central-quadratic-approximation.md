# Uniform quadratic approximation on a straight saddle segment

For each integer $n\ge 1$, let $u_n,v_n,q_n>0$ be real, $\phi_n\in\mathbb R$, $\epsilon_n\in\{-1,1\}$, and $\zeta_n\in\mathbb C$. Let $\gamma_n(x)=\zeta_n+\epsilon_n i e^{-i\phi_n/2}x$ for $-u_n\le x\le v_n$, oriented by increasing $x$. Suppose $f_n$ is holomorphic on an open neighborhood of the segment and $\zeta_n$ is a simple saddle of $|e^{f_n}|$, with $f_n'(\zeta_n)=0$ and $f_n''(\zeta_n)=q_n e^{i\phi_n}$. Set $Q_n(z)=\tfrac12 f_n''(\zeta_n)(z-\zeta_n)^2$. If

$$\sup_{-u_n\le x\le v_n}\big|f_n(\gamma_n(x))-f_n(\zeta_n)-Q_n(\gamma_n(x))\big|\longrightarrow 0,$$

then

$$\frac{\int_{\gamma_n}e^{f_n(z)}\,dz}{e^{f_n(\zeta_n)}\int_{\gamma_n}e^{Q_n(z)}\,dz}\longrightarrow 1\qquad(n\to\infty).$$

Here $\int_{\gamma_n}H(z)\,dz=\int_{-u_n}^{v_n}H(\gamma_n(x))\gamma_n'(x)\,dx$, and the denominator is nonzero for every $n$.

## Depends on

- [Saddle of a holomorphic modulus](modulus-saddle.md)

## Proof depends on

- [Quadratic Gaussian integral on an oriented segment](oriented-quadratic-segment.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, Analytic Combinatorics, 1st ed., Cambridge University Press (2009), https://ac.cs.princeton.edu/home/AC.pdf, §VIII.3, Eqs. (16)–(18), printed pp. 552–553.
