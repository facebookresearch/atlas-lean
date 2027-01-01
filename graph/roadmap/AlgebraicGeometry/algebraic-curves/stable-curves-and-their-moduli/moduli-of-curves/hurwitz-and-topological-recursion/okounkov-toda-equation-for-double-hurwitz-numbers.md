# Okounkov's 2D Toda hierarchy theorem for double Hurwitz numbers

Let $P=(p_k)_{k\ge1}$ and $P'=(p'_k)_{k\ge1}$ be independent power-sum variables. For $d,r\ge0$ and partitions $\mu,\nu$ of $d$, let $H^\bullet_r(\mu,\nu)$ count possibly disconnected degree-$d$ covers of $\mathbb P^1$ with profiles $\mu,\nu$ over $0,\infty$ and transposition monodromy at $r$ additional fixed distinct points, with no other branch points. Each isomorphism class is weighted by the reciprocal of the order of its automorphism group. At $d=r=0$ the empty cover has weight $1$; for $d<2$ and $r>0$ the count is zero. Set $p_\mu=\prod_i p_{\mu_i}$ and $p'_\nu=\prod_i p'_{\nu_i}$, with empty products equal to $1$. With formal degree marker $Q$ and branch-point marker $u$, set

$$
\tau_{\mathrm{DH}}(P,P';u,Q)=\sum_{d,r\ge0}Q^d\frac{u^r}{r!}\sum_{\mu,\nu\vdash d}H^\bullet_r(\mu,\nu)\,p_\mu p'_\nu.
$$

**Theorem (Okounkov).** In the Toda times $t_k=p_k/k$ and $s_k=p'_k/k$, the family indexed by $n\in\mathbb Z$ given by

$$
\tau_n(P,P';u,Q)=Q^{n^2/2}\exp\!\left(\frac{n(4n^2-1)}{24}u\right)\tau_{\mathrm{DH}}(P,P';u,e^{nu}Q)
$$

is a $2$D Toda $\tau$-sequence in the [Hirota residue convention for these times](fermionic-bilinear-criterion-for-2d-toda.md). Half-integral powers of $Q$ are interpreted using a formal $Q^{1/2}$. In particular, $\tau_0=\tau_{\mathrm{DH}}$. Its lowest mixed Toda equation, with $P,P',u$ held fixed in the two degree shifts, is

$$
\frac{\partial^2}{\partial p_1\partial p'_1}\log\tau_{\mathrm{DH}}(P,P';u,Q)
=Q\frac{\tau_{\mathrm{DH}}(P,P';u,e^uQ)\,\tau_{\mathrm{DH}}(P,P';u,e^{-u}Q)}{\tau_{\mathrm{DH}}(P,P';u,Q)^2}.
$$

The logarithm and inverse are formal because the constant term in $Q$ is $1$. The logarithm, not the Toda $\tau$-function itself, counts connected covers.

The charged vacuum formula realizes the displayed family using the same operator $Q^H e^{uF_2}$ at every charge. In a nonzero summand of the fermionic tensor operator $\Omega$, inserting the half-integer position $k$ in one wedge increases the $H,F_2$ eigenvalues by $k,k^2/2$, while removing it from the other decreases them by the same amounts. This proves the tensor commutation required by the bilinear criterion. For the lowest mixed equation, use both lattice indices equal to zero and equal first-time arguments in the residue identity. Take the term linear in an auxiliary variable $a$ when the two second-time arguments are $\mathbf s+a(1,0,\ldots)$ and $\mathbf s-a(1,0,\ldots)$. The resulting bilinear differential expression is $\tau_0\partial_{t_1}\partial_{s_1}\tau_0-(\partial_{t_1}\tau_0)(\partial_{s_1}\tau_0)=\tau_1\tau_{-1}$. The two exponential prefactors on the right cancel, and their degree prefactors multiply to $Q$.

With the lattice indices and second-time arguments equal, the residue identity reduces to the KP bilinear identity in the first times. Symmetry between the two profiles gives the same conclusion in the second times. In particular, setting $p'_1=1$ and $p'_k=0$ for $k>1$ retains exactly the covers with trivial profile over $\infty$, giving the disconnected simple Hurwitz series as a KP $\tau$-function in the first times.

## Depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Fermionic bilinear criterion for 2D Toda matrix elements](fermionic-bilinear-criterion-for-2d-toda.md)

## Proof depends on

- [Charged semi-infinite wedge and its operators](charged-semi-infinite-wedge.md)
- [Charged vacuum formula for double Hurwitz numbers](charged-vacuum-formula-for-double-hurwitz.md)
- [Fermionic bilinear criterion for 2D Toda matrix elements](fermionic-bilinear-criterion-for-2d-toda.md)

## Sources

- A. Okounkov, [*Toda equations for Hurwitz numbers*](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2000/0007/0004/MRL-2000-0007-0004-a010.pdf), Math. Res. Lett. 7 (2000), §2.3, pp. 449–450 (covering series and its logarithm); §§2.6–2.8, pp. 451–452 (charge sequence (8), its degree shift, and lowest equation (10)).
