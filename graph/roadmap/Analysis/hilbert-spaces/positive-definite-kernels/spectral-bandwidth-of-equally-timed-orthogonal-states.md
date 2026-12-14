# Spectral bandwidth of equally timed orthogonal states

Fix $N\ge2$, $T>0$, a self-adjoint operator $A$ and a unit vector $v$. Suppose the scalar spectral law of $v$ is supported in $[a,a+W]$. No bound is required on $A$ away from the spectral space seen by $v$. The Gram matrix of $v,e^{-iTA}v,\ldots,e^{-i(N-1)TA}v$ is the identity only if

$$TW\ge B_N:=2\pi(N-1)/N.$$

Equality is attainable, and at equality the scalar law is **exactly uniform** on the $N$ energies $a+2\pi j/(NT)$, $0\le j<N$. This is a statement about a band's ordinary width, not the length of an unmarked arc after reducing energies modulo $2\pi/T$.

There is a quantitative version with two independent errors. In the scaled energy coordinate $x=T(\lambda-a)$ write $\mu$ for the state law, $s_j=2\pi j/N$ for the critical grid, and $\sigma=N^{-1}\sum_{j=0}^{N-1}\delta_{s_j}$. Suppose $\mu$ is supported in $[0,B_N+\varepsilon]$ with $0\le\varepsilon\le1$ and put

$$\eta=\max_{1\le k<N}|\langle v,e^{-ikTA}v\rangle|.$$

Then $W_2(\mu,\sigma)\le C_N\sqrt{\varepsilon+\eta}$, where $W_2$ uses the **ordinary line distance** and $C_N$ depends only on $N$. In energy rather than scaled-energy units divide this distance bound by $T$. The transport controls both distance to the grid and the amount of mass assigned to each grid point. For every fixed $N\ge3$ the exponent $1/2$ cannot be improved even if one error is identically zero: there are sharp examples both at the critical width and with an exactly orthogonal orbit.

## Depends on

- [The Fejér kernel](../../harmonic-analysis/fourier-series/fej-r-kernel-and-fej-r-s-theorem/fejer-kernel.md): the Fejér kernel of order $N-1$ on the angle circle, divided by $N$ and translated to the $N$ grid points, gives nonnegative cardinal weights. They will be used as transport probabilities for the **real** energy coordinate. The squared Wasserstein distance here is the infimum of $\int |x-y|^2\,d\pi(x,y)$ over joint probability measures with the specified marginals.

## Proof depends on

- [Scalar spectral measure of a vector](../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): restrict by spectral projection to the observed band; there the generator is bounded. The spectral integral gives the orbit overlaps by cosine and sine integration, so $m_k=\int e^{ikx}d\mu(x)$ satisfies $|m_k|=|\langle v,e^{-ikTA}v\rangle|$. The Gram entries depend only on the lag, with a known phase due to the left endpoint and conjugation according to orientation. Exact orthogonality is equivalent to $m_1=\cdots=m_{N-1}=0$. Conversely every law on such a band is realized by multiplication by $a+x/T$ and the constant vector in $L^2(\mu)$.

**The bandwidth witness.** Let $B=B_N=s_{N-1}$. Use the real polynomial in trigonometric functions

$$P(x)=\sin(x/2)\sin((B-x)/2)\prod_{j=1}^{N-2}\sin^2((x-s_j)/2).$$

The empty product is one. There are $2(N-1)$ half-angle factors, hence $P$ has integral Fourier frequencies and degree at most $N-1$. On $[0,B]$ it is nonnegative, with simple zeros at the two endpoints and double zeros precisely at the interior grid sites. Its constant Fourier coefficient is zero: averaging any polynomial of this degree over the grid extracts that coefficient by the finite geometric sum, and all grid values of $P$ vanish. Thus if $TW\le B$ and the samples are orthogonal, $\int P\,d\mu=0$, forcing support on the grid. Write its masses as $p_j$, including zeros. Inverting the $N$-point discrete Fourier transform of $(m_0,\ldots,m_{N-1})=(1,0,\ldots,0)$ gives $p_j=1/N$ for every $j$. The last point cannot be omitted, so $TW\ge B$. The grid law itself gives orthogonality, proving attainment and rigidity.

**Concentration from approximate moments.** Let $d(x)=\min_j|x-s_j|$. There is $c_N>0$ with $P(x)\ge c_N d(x)^2$ on $[0,B]$: off the zeros take the infimum of $P/d^2$, using the strictly positive quadratic limits at interior zeros and the positive simple inward slopes at the endpoints (there the quotient tends to infinity). Write $K_N=\sum_{k\ne0}|\widehat P(k)|$ for its finite trigonometric coefficient sum and $L_N=\max_{[B,B+1]}|P'|$. Then $|\int P\,d\mu|\le K_N\eta$ and $P\ge-L_N\varepsilon$ on the extension. As $d(x)\le\varepsilon$ on that extension, this gives

$$\int d(x)^2\,d\mu(x)\le c_N^{-1}(K_N\eta+L_N\varepsilon)+\varepsilon^2.$$

**Assigning mass, not just support.** Set $D_j(x)=N^{-1}\sum_{k=0}^{N-1}e^{ik(x-s_j)}$ and $p_j(x)=|D_j(x)|^2$. Discrete orthogonality in $j$ gives $\sum_jp_j=1$ pointwise and $D_j(s_l)=\mathbf1_{j=l}$. Map each $x$ to grid site $s_j$ with probability $p_j(x)$. If $s_l$ is nearest, $|D_j(x)|\le (N-1)d(x)/2$ for $j\ne l$ by differentiating the finite sum. All transport distances are at most $B+1$, so the conditional squared cost is at most $H_Nd(x)^2$, with $H_N=1+(N-1)^3(B+1)^2/4$. The image weights $w_j=\int p_j\,d\mu$ differ from $1/N$ by at most $(1-1/N)\eta$, by expanding the $N^2$ terms of the square (the $N$ diagonal terms give $1/N$). Keeping the common grid mass and moving only the excess to the deficit sites costs at most $B^2(N-1)\eta/2$ in squared distance. The triangle inequality for $W_2$ and $\varepsilon^2\le\varepsilon$ give, for example,

$$C_N=\sqrt{H_N\big(1+(K_N+L_N)/c_N\big)}+B\sqrt{(N-1)/2}.$$

**Sharpness with width exact.** Fix an interior grid site, possible for $N\ge3$. Split its mass equally between two sites displaced by $\pm h$, leaving all other masses fixed. For small positive $h$ the support still spans exactly $[0,B]$. Each moment of order $1\le k<N$ changes by $N^{-1}e^{iks_j}(\cos(kh)-1)$, hence $\eta=O_N(h^2)$ and is positive. Moving either split mass to *any* grid point costs at least $h^2$ per unit mass, giving $W_2\ge h/\sqrt N$.

**Sharpness with orthogonality exact.** Start from the same grid and split the same site, but now allow all $N$ total site weights and the last $N-1$ site centers to vary, keeping the first center fixed at zero. At the split site use half its variable weight at each of its center offsets $\pm h$. Impose the $2N-1$ real equations for total mass one and vanishing real and imaginary parts of the first $N-1$ moments. At $h=0$ the uniform grid solves them. The square Jacobian in the variable weights and centers is nonsingular. Indeed a real vector in its left nullspace represents a real trigonometric polynomial $Q$ of degree at most $N-1$, which must satisfy $Q(s_j)=0$ for all $j$ by the weight columns and $Q'(s_j)=0$ for $1\le j<N$ by the center columns, all original weights being positive. These are $2N-1$ zeros counted with multiplicity in one period. Multiplying by $e^{i(N-1)x}$ gives an ordinary polynomial in $e^{ix}$ of degree at most $2N-2$; multiplicities are preserved by the nonvanishing local derivative of $e^{ix}$. It follows that $Q=0$ and the columns have full rank.

The smooth implicit function theorem now supplies a unique nearby branch of weights and centers for all small $h$. Because the equations are even in $h$, the branch is even and all its changes are $O_N(h^2)$. Thus all weights remain positive and the centers stay ordered. The two split sites remain at least $h/2$ from every grid site for small $h>0$, with combined mass at least $1/(2N)$, so $W_2\ge h/\sqrt{8N}$. The rightmost site is $B+O_N(h^2)$ and the leftmost is zero. By the exact threshold and equality classification its width is strictly greater than $B$, since its split law is not the grid law. This gives $0<\varepsilon=O_N(h^2)$ with $\eta=0$, precluding every exponent above $1/2$ in this second regime as well.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=157), AMS Graduate Studies in Mathematics 157 (2014), §5.1, Theorem 5.1(i), printed pp. 145–146, for the strongly continuous unitary group; §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral integral and vector-state identities. The bandwidth threshold and equality case, transport estimate and two sharpness constructions are proved here.
