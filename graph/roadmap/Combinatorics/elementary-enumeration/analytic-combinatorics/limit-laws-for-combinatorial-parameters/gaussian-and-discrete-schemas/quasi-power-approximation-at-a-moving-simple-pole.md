# Quasi-power approximation at a moving simple pole

Take a power series $F(z,u)=\sum_{n,k\ge0} f_{n,k}z^nu^k$ analytic at $(0,0)$. Take $0<\rho<R$ and $\epsilon>0$, and suppose that on a neighbourhood of $\{|z|\le R\}\times\{|u-1|<\epsilon\}$ one has $F=N/D$ with $N,D$ holomorphic there, that $D(\cdot,1)$ has exactly one zero in $|z|\le R$, simple and at $\rho$, and that $N(\rho,1)\ne0$. Let $\rho(u)$ be the analytic root of $D(\rho(u),u)=0$ with $\rho(1)=\rho$, and suppose that for all sufficiently large $n$ the series $f_n(u)=\sum_{k\ge0} f_{n,k}u^k$ converges on a common neighbourhood of $1$ and equals the $z^n$ Taylor coefficient of $N/D$ there. Put $B(u)=\rho/\rho(u)$. Then $f_n(1)\ne0$ for all sufficiently large $n$, and there are a function $A$ holomorphic at $u=1$ with $A(1)=1$ and numbers $\kappa_n\to+\infty$ such that, uniformly on a fixed neighbourhood of $u=1$,

$$\frac{f_n(u)}{f_n(1)}=A(u)\,B(u)^n\bigl(1+O(\kappa_n^{-1})\bigr).$$

## Depends on

None.

## Proof depends on

- [Uniform coefficient extraction at a moving simple pole](uniform-coefficient-extraction-at-a-moving-simple-pole.md)

## Proof outline

With $c(u)=-N(\rho(u),u)/(\rho(u)D_z(\rho(u),u))$, the uniform estimate at the moving pole gives $f_n(u)=c(u)\rho(u)^{-n}+O(r^{-n})$ on a fixed neighbourhood of $u=1$, for a fixed $r$ with $\sup_u|\rho(u)|<r<R$, with $c(u)\ne0$. At $u=1$ this gives $f_n(1)\ne0$ for large $n$, since $c(1)\ne0$. Dividing the estimate at $u$ by the one at $u=1$ gives the quasi-power form with $A(u)=c(u)/c(1)$ and $\kappa_n=\kappa^n$ for a constant $\kappa>1$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.6, proof of Theorem IX.9: the quasi-power approximation of the form $A(u)(\rho(1)/\rho(u))^n$ announced in its first paragraph, p. 656; Eqs. (40)–(41) and the estimate after (41), p. 657](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [errata](https://ac.cs.princeton.edu/errata), entry for p. 657: the first term of the estimate after (41) is negated.
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, the horizontal coefficient series and its normalisation, p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
