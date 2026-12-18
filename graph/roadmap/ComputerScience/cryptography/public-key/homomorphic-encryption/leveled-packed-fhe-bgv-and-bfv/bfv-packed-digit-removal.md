# The packed BFV digit removal step

Let $p$ be prime, $e>r\ge1$ integers, and $m$ a positive integer coprime
to $p$. Write $\Phi_m$ for the $m$th cyclotomic polynomial,
$n=\deg\Phi_m$, $d=\operatorname{ord}_m(p)$ and $k=n/d$. Set
$R=\mathbb Z[X]/(\Phi_m)$ and $R_b=R/bR$ for a positive integer $b$.

In the FV variant of bootstrapping, the plaintext modulus is $p^r$ and
the ciphertext modulus after switching is $p^e$. For switched components
$c'_0,c'_1\in R_{p^e}$ and secret $s\in R_{p^e}$, take representatives in
$R$. The input to the
coefficient transform is the residue $u\in R_{p^e}$ of the inner product

$$
c'_0+c'_1s=p^{e-r}M+v+\alpha p^e,
$$

where $M\in R$ represents the message in $R_{p^r}$, $v\in R$ is the error
and $\alpha\in R$ accounts for the choice of lifts.

Write $u=\sum_{i=0}^{n-1}u_iX^i$. In the coefficient layout of Chen and
Han, batch $j$ has entry $u_{jk+\ell}$ in slot $\ell$ for $0\le j<d$ and
$0\le\ell<k$. These entries are scalars in $\mathbb Z/p^e\mathbb Z$ inside
the slots of the degree-$d$ extension. For each entry $x$, write

$$
x\equiv\sum_{h=0}^{e-1}x_hp^h\pmod{p^e},
$$

using balanced digits for odd $p$ and $x_h\in\{0,1\}$ for $p=2$.
The digit step first replaces $x$ by $\sum_{h=e-r}^{e-1}x_hp^h$ modulo
$p^e$, then divides this multiple of $p^{e-r}$ by $p^{e-r}$ with result
modulo $p^r$. The inverse coefficient layout puts the output of slot
$\ell$ in batch $j$ at exponent $jk+\ell$ in $R_{p^r}$.

## Depends on

- [Plaintext Ring](../../../privacy-preserving-machine-learning/encrypted-inference/plaintext-ring.md)
- [Plaintext Slots](../../../privacy-preserving-machine-learning/encrypted-inference/plaintext-slots.md)
- [Multiplicative order modulo $n$](../../../../../NumberTheory/congruences/congruences-modular-arithmetic/primitive-roots-modulo-prime-powers/mul-ord-mod.md)
- [Balanced digit blocks in an odd base](balanced-digit-blocks.md)

## Proof depends on

None.

## Sources

- Hao Chen and Kyoohyung Han, "Homomorphic Lower Digits Removal and Improved FHE Bootstrapping", *EUROCRYPT 2018*, LNCS 10820, [proceedings version](https://doi.org/10.1007/978-3-319-78381-9_12), §2.1, pp. 319–320; §3.1, p. 321, digit removal; §§4.1–4.2, Figure 1 and the FV modification, pp. 327–328.
