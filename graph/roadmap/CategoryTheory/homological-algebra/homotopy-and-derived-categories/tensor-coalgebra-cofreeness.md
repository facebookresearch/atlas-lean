# Cofreeness of the tensor coalgebra among conilpotent coalgebras

Let $R$ be a commutative ring, $V$ a graded $R$-module, $T^c(V)$ its tensor coalgebra and $p\colon T^c(V)\to V$ the projection onto the words of length one. Linear maps are homogeneous $R$-linear maps, and tensor products of maps follow the Koszul rule $(f\otimes g)(x\otimes y)=(-1)^{|g||x|}f(x)\otimes g(y)$.

1. **Coalgebra maps.** Let $C$ be a conilpotent coaugmented dg coalgebra, with its differential ignored. For every linear map $\varphi\colon C\to V$ of degree $0$ with $\varphi(1)=0$ there is exactly one linear map $\Phi\colon C\to T^c(V)$ of degree $0$ that commutes with the coproducts, the counits and the coaugmentations and satisfies $p\circ\Phi=\varphi$, namely

    $$
    \Phi(x)=\varepsilon(x)\,1+\sum_{n\ge 1}\varphi^{\otimes n}\bigl(\bar\Delta^{(n)}(x-\varepsilon(x)1)\bigr),
    $$

    a finite sum by conilpotence.

2. **Coderivations.** For every integer $k$ and every linear map $\psi\colon T^c(V)\to V$ of degree $k$ vanishing on $V^{\otimes 0}$ there is exactly one coderivation $D$ of $T^c(V)$ of degree $k$, that is a linear map with $\Delta\circ D=(D\otimes\mathrm{id}+\mathrm{id}\otimes D)\circ\Delta$, such that $p\circ D=\psi$. Writing $\psi_m$ for the restriction of $\psi$ to $V^{\otimes m}$, it vanishes on $1$ and is

    $$
    D[v_1|\cdots|v_n]=\sum_{m=1}^{n}\sum_{i=1}^{n-m+1}(-1)^{k(|v_1|+\cdots+|v_{i-1}|)}[v_1|\cdots|v_{i-1}|\psi_m(v_i\otimes\cdots\otimes v_{i+m-1})|v_{i+m}|\cdots|v_n].
    $$

3. **Square-zero test.** If $k$ is odd, $D\circ D$ is a coderivation of degree $2k$, so $D\circ D=0$ exactly when $p\circ D\circ D=0$.

## Expansion

A good expansion first checks the three parts against Chapter 1 of Loday and Vallette, where the section and page are still to be identified, and notes whether the source states them over a commutative ring or over a field. It then has a page for the coalgebra map with a given projection, one for the coderivation with a given projection and its explicit formula, and one for the test for a square-zero coderivation of odd degree.

## Depends on

- [Tensor coalgebra of a graded module](tensor-coalgebra.md)
- [Conilpotent coaugmented dg coalgebras](conilpotent-dg-coalgebra.md)

## Proof depends on

None.

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 1 (cofreeness of the tensor coalgebra among conilpotent coalgebras, and its coderivations), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
