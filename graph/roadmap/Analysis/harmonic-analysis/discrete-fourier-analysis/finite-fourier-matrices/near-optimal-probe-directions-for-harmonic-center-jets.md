# Near-optimal probe directions for harmonic center jets

A real harmonic function on the unit disk has the expansion $u=A_0+\sum_{\ell\ge1}r^\ell\big(A_\ell\cos(\ell\theta)+B_\ell\sin(\ell\theta)\big)$, so its center Taylor coefficient of order $\ell\ge1$ on the ray at angle $\phi$ (radial derivative divided by $\ell!$) is $A_\ell\cos(\ell\phi)+B_\ell\sin(\ell\phi)$. Choose $2\le k<n$ labeled rays at angles $\phi_j$ with weights $w_j>0$, $\sum_j w_j=1$, and read these coefficients on every ray at each order $1\le\ell<n$, reading $j$ multiplied by $\sqrt{w_j}$. Put

$$z_j=e^{2i\phi_j},\qquad S_\ell=\sum_{j=1}^k w_j z_j^\ell,\qquad M=\max_{1\le\ell<n}|S_\ell|,\qquad b=\frac{n-k}{k(n-1)}.$$

Then $M^2\ge b$. Write $\varepsilon=M^2-b$, $\delta=\sqrt{n(n-1)\varepsilon}$, and set

$$ B=\frac{k}{n}\big(1+2\pi(n-1)\big),\qquad \delta_0=\min\left(1,\frac{n}{4k},\frac{n}{12k(n-1)},\frac{1}{2k^2(1+2B)}\right).$$

If $\delta<\delta_0$, rotate the doubled angles so that $z_1=1$ and round each $z_j$ to its nearest $n$th root of unity $e^{2\pi i a_j/n}$. Then the nearest root is unique, the sites $a_1,\dots,a_k$ are distinct, and they form an **exact** cyclic difference set in $\mathbb Z/n\mathbb Z$: each nonzero element occurs exactly $k(k-1)/(n-1)$ times among the ordered differences $a_i-a_j$, $i\ne j$. Each weight differs from $1/k$ by at most $\delta/n$, each doubled angle (after the rotation) is within circle distance $2\pi k\delta/n$ of its rounded value, and each probe angle, modulo $\pi$, is within half that distance.

## Depends on

- [Poisson extension on a ball](../../../potential-theory/green-s-identities-and-green-s-functions/poisson-extension-on-a-ball.md): the expansion of a harmonic function on the disk that defines the coefficients $A_\ell,B_\ell$ read by the probes.

## Proof depends on

- [Welch lower bound on mutual coherence](../../../../ComputerScience/machine-learning/transformers-and-language-models/mechanistic-interpretability/welch-lower-bound-on-mutual-coherence.md): applied to the $n$ unit rows $(\sqrt{w_j}z_j^a)_j$, $0\le a<n$, it gives $M^2\ge b$.
- [Entry formula of the normalized discrete Fourier matrix](dft-matrix-apply.md): the characters of $\mathbb Z/n\mathbb Z$ used to invert the ordered-difference counts of the rounded sites.

## Expansion

A good expansion links:

- The defect identity $\|V^*V-(n/k)I\|_{HS}^2=n+2\sum_{\ell=1}^{n-1}(n-\ell)|S_\ell|^2-n^2/k$ for $V_{aj}=\sqrt{w_j}z_j^a$.
- Fourier inversion on $\mathbb Z/n\mathbb Z$ for the ordered-difference counts of a set of sites.

## Related topics

- [Equiangular tight frames and Gerzon's upper bound](../../../../ComputerScience/machine-learning/transformers-and-language-models/mechanistic-interpretability/equiangular-tight-frames-and-gerzon-bound.md): gives the classical equiangular tight-frame setting and a dimension obstruction.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4, (6.4.9)–(6.4.10), printed p. 227, and (6.4.12)–(6.4.14), printed pp. 228–229, for the angular expansion and disk Poisson formula.

The main result is derived here.
