# Critical honeycomb arch-moment increment is comparable to bridge mass

Let $M_N$ be the straight-strip rightward arch moment and $B_N$ the
straight-strip bridge mass. There exist real constants $a,b>0$ such that for
every integer $N\ge1$,

$$
aB_N\le M_{N+1}-M_N\le bB_N.
$$

## Depends on

- [Rightward arch-displacement moment](displacement-moment.md)
- [Total strip bridge mass](../strip-mass.md)

## Proof depends on

- [Critical strip summability](strip-sums-finite.md)
- [Monotonicity of strip bridge mass](bridge-mass-monotone.md)

## Expansion

Give the signed boundary flux identity on the stepped domain joining widths $N$
and $N+1$ its own page (Step 1 of the proof below). It uses that domain's left
and right arch terms and its side kernel; it is not another straight-strip
identity. The proof can choose the step at position zero.

## Proof

The comparison is derived here from the published results under Sources.

Put $\rho=(2+\sqrt2)^{-1/2}$. All walks below start at $U_{0,0}$ and repeat no
vertex, and a walk with $\ell$ listed vertices has weight $\rho^\ell$. The vertex
$U_{i,j}$ has the neighbors $D_{i,j-1}$ below, $D_{i,j}$ on the right and
$D_{i-1,j}$ on the left, and $U_{i,j+1}$ is above $D_{i,j}$. Let $S_N$ be the
strip of the rows $0\le j<N$. For $s\in\mathbb Z$ let $\Omega_s$ be $S_N$
together with all $U_{i,N}$ and $D_{i,N}$ with $i\ge s$, so that
$S_N\subset\Omega_s\subset S_{N+1}$. Exactly one vertex of $\Omega_s$ has its
left neighbor outside $\Omega_s$: the vertex $U_{s,N}$, with left neighbor
$D_{s-1,N}$. No right neighbor is outside.

**Step 1: flux through the stepped domain.** Let $A^+_s$, $A^-_s$, $C_s$ and
$E_s$ be the total weights of the walks in $\Omega_s$ that end at some $U_{k,0}$
with $k>0$, at some $U_{k,0}$ with $k<0$, at a vertex whose upper neighbor is
outside $\Omega_s$, and at $U_{s,N}$. They are finite, because the sum over all
walks in $S_{N+1}$ is finite (Beaton et al., Corollary 8). Then

$$
A^+_s-A^-_s=\tan(\pi/8)\,E_s.
$$

For the proof, draw the lattice with the edges from $U_{i,j}$ to $D_{i,j-1}$,
$D_{i,j}$ and $D_{i-1,j}$ in the directions $-90^\circ$, $30^\circ$ and
$150^\circ$. Let $o$ be the midpoint of the edge below $U_{0,0}$. For
$L>|s|$ keep only the vertices of $\Omega_s$ with first index between $-L$ and
$L$. Prolong every walk by half an edge at both ends, so that it runs from $o$
to the midpoint $z$ of an edge, and let $W$ be its total turning, positive to
the left. Let
$F(z)=\sum_\gamma e^{-5\mathrm iW(\gamma)/8}\rho^{\ell(\gamma)}$ be the sum over
the walks from $o$ to $z$ that use only kept vertices. By Duminil-Copin and
Smirnov, Lemma 1, the sum of $(z-v)F(z)$ over the midpoints $z$ of the three
edges at $v$ is $0$ for every kept vertex $v$. Add these relations over all $v$.
The edges between two kept vertices cancel, and what is left is
$\sum_z d(z)F(z)=0$, where $z$ runs over the edges with one kept end and $d(z)$
is the outward direction as a complex number of modulus $1$. The domain is
simply connected and $o$ is on its boundary, so $W$ depends only on $z$. It
is $-\pi$ below $U_{k,0}$ for $k>0$, $\pi$ below $U_{k,0}$ for $k<0$, $0$ above a
top vertex, and $\pi/3$ on the edge from $U_{s,N}$ to $D_{s-1,N}$. The empty
walk contributes $1$ to $F(o)$ and is the only walk that ends at $o$. A walk
that leaves through an edge at the left or right end lists more than $L$
vertices, so the sum of all these weights tends to $0$ as $L\to\infty$. The
other sums increase to $A^\pm_s$, $C_s$ and $E_s$. In the limit,

$$
-\mathrm i\bigl(1+e^{5\mathrm i\pi/8}A^+_s+e^{-5\mathrm i\pi/8}A^-_s\bigr)
+\mathrm iC_s+e^{5\mathrm i\pi/6}e^{-5\mathrm i\pi/24}E_s=0.
$$

The factor of $E_s$ is $e^{5\mathrm i\pi/8}$. Multiply by $\mathrm i$ and take
imaginary parts: $\sin(5\pi/8)(A^+_s-A^-_s)+\cos(5\pi/8)E_s=0$. This is the
claim, since $-\cos(5\pi/8)/\sin(5\pi/8)=\tan(\pi/8)$.

**Step 2: sum over the position of the step.** For $k\ge1$ let $H_s(k)$ and
$H_s(-k)$ be the total weights of the walks in $\Omega_s$ that end at $U_{k,0}$
and at $U_{-k,0}$. Reverse a walk that ends at $U_{-k,0}$ and add $k$ to every
first index: this gives a walk in $\Omega_{s+k}$ that ends at $U_{k,0}$. So
$H_s(-k)=H_{s+k}(k)$. The number $H_s(k)$ does not increase with $s$. It tends to
$K_{N+1}(k)$ as $s\to-\infty$ and to $K_N(k)$ as $s\to\infty$. So the
nonnegative terms $H_s(k)-H_{s+k}(k)$ add up over all $s$ to
$k\,(K_{N+1}(k)-K_N(k))$. Sum over $k\ge1$ and exchange the two sums. Both
moments are finite, so

$$
M_{N+1}-M_N=\sum_{s\in\mathbb Z}(A^+_s-A^-_s)=\tan(\pi/8)\sum_{s\in\mathbb Z}E_s.
$$

**Step 3: comparison with bridges.** Take a bridge of $S_N$ that ends at
$D_{s,N-1}$ and add the vertex $U_{s,N}$: this gives a walk counted by $E_s$.
Summed over $s$, this says $\rho B_N\le\sum_sE_s$. Take a walk counted by $E_s$
and add the vertex $D_{s-1,N}$, which is not in $\Omega_s$: this gives a bridge
of $S_{N+1}$. Summed over $s$, this says $\rho\sum_sE_s\le B_{N+1}$, and
$B_{N+1}\le B_N$. So $a=\rho\tan(\pi/8)$ and $b=\rho^{-1}\tan(\pi/8)$ have the
claimed property.

## Related statements

- [Critical honeycomb strip mass and horizontal displacement moment](../critical-honeycomb-strip-mass-and-displacement.md)

## Sources

- H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals $\sqrt{2+\sqrt2}$*, Ann. of Math. 175 (2012), 1653–1665, https://doi.org/10.4007/annals.2012.175.3.14, Definition 1 and Lemma 1, p. 1655 (the relation at a vertex), and the proof of Lemma 2, p. 1658 (the turning and the empty walk).
- N. R. Beaton, M. Bousquet-Mélou, J. de Gier, H. Duminil-Copin and A. J. Guttmann, *The critical fugacity for surface adsorption of self-avoiding walks on the honeycomb lattice is $1+\sqrt2$*, Comm. Math. Phys. 326 (2014), 727–754, https://doi.org/10.1007/s00220-014-1896-1, Corollary 8 at $y=1$ for the strip of height $T=N+1$ (the sum over all walks in the strip), numbered as in arXiv:1109.0358v5.
- D. Krachun and C. Panagiotis, *Quantitative sub-ballisticity of self-avoiding walk on the hexagonal lattice*, Ann. Probab. 54 (2026), 1109–1125, https://doi.org/10.1214/24-AOP1730, Remark 2 (the turning depends only on the endpoint) and Lemma 3 (the bridge mass does not increase), numbered as in the authors' accepted version (Remark 2 and Lemma 2.3 in arXiv:2310.17299v1). The comparison itself is not stated in these papers.
- OpenAI math repository.
