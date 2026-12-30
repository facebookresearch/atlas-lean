# Instability tongues of an inviscid Faraday mode

For a [cylindrical Faraday mode](mathieu-equation-for-faraday-waves.md) let $\omega_0>0$ be its unforced angular frequency, $g>0$ gravity, $\alpha\ge0$ the acceleration amplitude and $\Omega>0$ the drive angular frequency. Let $A(t)$ be the elevation amplitude at time $t\in\mathbb R$. In the variable $s=\Omega t/2$, set $u(s)=A(2s/\Omega)$ and write the equation as

$$
u''(s)+(a-2q\cos(2s))u(s)=0,\qquad
a=\frac{4\omega_0^2}{\Omega^2},\qquad q=\frac{\alpha a}{2g}.
$$

Call a parameter pair unstable if some real $C^2$ solution is unbounded on $\mathbb R$. For each fixed $q\ge0$, let $a$ vary over all of $\mathbb R$ when defining the characteristic values. These are the eigenvalues for which the same equation on $[0,\pi/2]$ has a nonzero real $C^2$ solution with the specified endpoint conditions. Write $D$ for zero value and $N$ for zero derivative, in left-to-right endpoint order. For integers $r\ge0$, take the $(r+1)$st eigenvalue in increasing order for each problem:

$$
NN:\ a_{2r}(q),\quad ND:\ a_{2r+1}(q),\quad
DN:\ b_{2r+1}(q),\quad DD:\ b_{2r+2}(q).
$$

For each integer $j\ge1$, the $j$th instability tongue has interior

$$
q>0,\qquad b_j(q)<a<a_j(q)
$$

in the physical range $a>0$. At either edge in this range with $q>0$, there is a nonzero bounded solution satisfying $u(s+\pi)=(-1)^j u(s)$, but another solution is unbounded. Thus these edges are unstable in the stated sense, though outside the open gap.

As $q\downarrow0$, both characteristic values tend to $a_j(0)=b_j(0)=j^2$, corresponding to $\omega_0=j\Omega/2$. The tip is a limiting resonance condition: when $q=0$ and $a>0$ every solution stays bounded.

## Depends on

- [Mathieu reduction for cylindrical Faraday modes](mathieu-equation-for-faraday-waves.md)
- [Regular Sturm–Liouville operator with separated boundary conditions](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/separated-boundary-operator.md)

## Proof depends on

- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/lowest-eigenvalue-minimum.md)
- [Alternating directions of one-dimensional band functions](../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/spectral-bands-from-cell-eigenvalues/alternating-directions-of-one-dimensional-band-functions.md)
- [One-dimensional Bloch–Floquet theorem and band criterion](../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/bloch-floquet-theorem-one-dimensional.md)
- [Stability of Hill's equation from its discriminant](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stability-of-hill-s-equation-from-its-discriminant.md)

## Sources

- S. Qadeer, [*Simulating Nonlinear Faraday Waves on a Cylinder*](https://escholarship.org/uc/item/1wz8p91n), PhD dissertation, University of California, Berkeley, 2018, ch. 1, p. 1, on the tongue indices; §4.4, p. 53, (4.26), and p. 56, (4.28) and the inviscid resonance condition. Here $a$ is Qadeer's $p_{mn}$ and $\Omega$ denotes the drive frequency in radians per unit time.
- G. Wolf, *Mathieu Functions and Hill's Equation*, NIST Digital Library of Mathematical Functions, version 1.2.9 (15 December 2026), [§28.2](https://dlmf.nist.gov/28.2), (28.2.1), (28.2.14)–(28.2.16), §28.2(iv) on uniqueness for $q\ne0$, Tables 28.2.1 and 28.2.2 and (28.2.25) for the equation, boundary conditions, edge multiplicities, parity and ordering. For the limit use (28.2.23)–(28.2.24) and the power series paragraph immediately following them in §28.2(v); [§28.17](https://dlmf.nist.gov/28.17) gives the boundedness convention and the unforced case.
- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), American Mathematical Society, 2012, preliminary edition hosted by Teschl, §5.4, Theorem 5.11, p. 160, and Lemma 5.12, (5.75), p. 162, for the enumeration of each separated spectrum; §5.6, pp. 176–177, (5.114), (5.119)–(5.121) and Theorem 5.28, and pp. 179–180, Theorem 5.33, (5.127)–(5.130), for the band endpoints at every index. Take unit leading coefficient and weight, period $\pi$, potential $2q\cos(2s)$ and spectral parameter $a$. For boundedness inside gaps and at simple edges see §3.6, pp. 94–95, (3.135)–(3.144) and Theorem 3.19.
