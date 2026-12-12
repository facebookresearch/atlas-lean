# Rosenlicht's lemma on a transcendental logarithmic or exponential generator

Let $(F,D)$ be a differential field of characteristic $0$ and $F(t)$ a differential extension field of $F$ with the same field of constants, $C_{F(t)}=C_F$, in which $t$ is transcendental over $F$ and either $Dt\in F$ or $Dt/t\in F$. Let $n\ge 0$, let $c_1,\dots,c_n\in F$ be linearly independent over $\mathbb Q$ (the empty family is independent), let $u_1,\dots,u_n$ be nonzero elements of $F(t)$ and let $v\in F(t)$. If

$$
\sum_{i=1}^{n} c_i\,\frac{D u_i}{u_i}+D v\in F[t],
$$

then $v\in F[t]$. Moreover, if $Dt\in F$ then every $u_i$ lies in $F$, and if $Dt/t\in F$ then for each $i$ there is an integer $\nu_i$ with $u_i/t^{\nu_i}\in F$.

**Proof route** (Rosenlicht, pp. 155–157).

- In a normal algebraic extension $K$ of $F$ in which the $u_i$ and $v$ split, write $u_i=g_i\prod_j(t-z_j)^{\mu_{ij}}$ with $g_i,z_j\in K$ and $\mu_{ij}\in\mathbb Z$, and $v=\sum_{\nu,j}h_{\nu j}(t-z_j)^{\nu}+(\text{an element of }K[t])$ with $\nu<0$. The hypothesis becomes an identity in $K(t)$.
- Each fraction $(Dt-Dz_j)/(t-z_j)$ is in lowest terms, with a nonzero linear numerator, except when $Dt/t\in F$ and $z_j=0$, where it equals $Dt/t\in F$; this uses the uniqueness of the derivation on $K$ and that every constant of $F(t)$ lies in $F$.
- Where $h_{\nu j}\ne0$ the derivative of $h_{\nu j}(t-z_j)^{\nu}$ has, in lowest terms, a denominator that is a power of $t-z_j$ of positive degree (above $1$ except in the exceptional case), and no other term cancels it, so every $h_{\nu j}=0$ and $v\in K[t]\cap F(t)=F[t]$.
- What remains is $\sum_j\bigl(\sum_i c_i\mu_{ij}\bigr)(Dt-Dz_j)/(t-z_j)\in K[t]$, which forces $\sum_i c_i\mu_{ij}=0$ for every $j$ (except $z_j=0$ in the case $Dt/t\in F$). The independence of the $c_i$ over $\mathbb Q$ gives $\mu_{ij}=0$, so $u_i\in F$ if $Dt\in F$, and $u_i/t^{\nu_i}\in F$ with $\nu_i=\mu_{ij}$ at $z_j=0$ if $Dt/t\in F$.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Proof depends on

- [A derivation extends to an extension field](derivation-extends-to-field-extensions.md), for the uniqueness: a derivation of a normal algebraic extension $K$ of $F$ commutes with every automorphism of $K$ over $F$.

## Sources

- M. Rosenlicht, "Liouville's theorem on functions with elementary integrals," *Pacific J. Math.* 24 (1968), 153–161, <https://doi.org/10.2140/pjm.1968.24.153>, Lemma, p. 155 (statement) and pp. 155–157 (proof: over a normal algebraic extension $K$ of $F$ the elements $u_i$ and $v$ split into linear factors in $t$, and in the resulting identity in $K(t)$ no term cancels).
