# Boyd weighted contraction for recursive utility

A Lipschitz recursive aggregator combined with a weight function that grows slowly along the shift makes the recursive-utility operator a contraction in a weighted sup norm, so recursive utility and the Ramsey value function exist uniquely even when consumption and returns are unbounded.

**Setting.** Let $\mathcal{C}$ be a set of nonnegative consumption sequences $c=(c_0,c_1,\dots)$, closed under the shift $(Sc)_t=c_{t+1}$, with the product topology. An aggregator $W:\mathbb{R}_+\times\mathbb{R}\to\mathbb{R}$ is continuous, increasing in both arguments, and Lipschitz in its second argument with constant $\delta\in(0,1)$:

$$
|W(z,a)-W(z,a')|\le\delta|a-a'|.
$$

Let $\varphi:\mathcal{C}\to(0,\infty)$ be continuous with $M=\sup_{c}|W(c_0,0)|/\varphi(c)<\infty$ and $\kappa=\sup_{c}\varphi(Sc)/\varphi(c)$ satisfying $\delta\kappa<1$. Let $C_\varphi$ be the continuous functions $f$ on $\mathcal{C}$ with $\|f\|_\varphi=\sup_c|f(c)|/\varphi(c)<\infty$, and $(T_Wf)(c)=W(c_0,f(Sc))$.

**Theorem (Boyd 1990).** $T_W$ maps $C_\varphi$ into itself and is a contraction of modulus $\delta\kappa$, so there is a unique $U\in C_\varphi$ with $U(c)=W(c_0,U(Sc))$ for all $c$, and $T_W^mf\to U$ for every $f\in C_\varphi$. For the Ramsey problem $V(k)=\sup_{0\le k'\le g(k)}W(g(k)-k',V(k'))$ with continuous increasing technology $g$ and continuous increasing weight $\psi$ satisfying $\sup_k|W(g(k),0)|/\psi(k)<\infty$, $|W(0,0)|<\infty$ and $\delta\sup_k\psi(g(k))/\psi(k)<1$, the Bellman operator is a contraction on the $\psi$-weighted space and its fixed point is the unique value function there.

## Depends on

None.

## Proof depends on

- [Blackwell sufficient conditions for a contraction](../../recursive-dynamic-programming/blackwell-sufficiency-conditions-for-contraction.md)

## Expansion

- Continuity of $W$ and of the shift in the product topology make $T_Wf$ continuous, and $|T_Wf(c)|\le(M+\delta\kappa\|f\|_\varphi)\varphi(c)$ gives finite weighted norm.
- The Lipschitz bound gives $|T_Wf(c)-T_Wh(c)|\le\delta\|f-h\|_\varphi\varphi(Sc)\le\delta\kappa\|f-h\|_\varphi\varphi(c)$; $C_\varphi$ is complete, so the Banach fixed-point theorem applies.
- For the Ramsey operator the same estimate uses $\psi(k')\le\psi(g(k))$ for $k'\le g(k)$, which is where monotonicity of $\psi$ enters.

## Sources

- [Boyd, Recursive utility and the Ramsey problem, Journal of Economic Theory 50 (1990)](https://doi.org/10.1016/0022-0531(90)90006-6)
