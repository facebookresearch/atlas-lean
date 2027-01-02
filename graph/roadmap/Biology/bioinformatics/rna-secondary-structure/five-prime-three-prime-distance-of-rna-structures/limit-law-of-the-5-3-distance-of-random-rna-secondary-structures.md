# Limit law of the 5'–3' distance of random RNA secondary structures

**Setting.** An RNA secondary structure of length $n$ is a diagram on vertices $1,\dots,n$ with backbone edges $(i,i+1)$ and a set of non-crossing arcs (base pairs) in the upper half-plane, each vertex in at most one arc, with no arcs of the form $(i,i+1)$. Its *5'–3' distance* is the length of a shortest path from vertex $1$ to vertex $n$ using backbone edges and arcs. For $n\ge1$, let $w(n,d)$ be the number of structures of length $n$ with distance $d$, $w(n)=\sum_d w(n,d)$, and let

$$S(z)=\frac{1-z+z^2-\sqrt{(z^2+z+1)(z^2-3z+1)}}{2z^2}$$

be the generating function of secondary structures by length. The length series are formal
power series in $z$, with the square root chosen to have constant term $1$. The empty
structure contributes $1$ to $S$ but has no endpoints, so $w(0,d)=0$ for all $d$.
At length $1$ the endpoints coincide and the distance is $0$.

**Theorem.**

1. For every real $u$, the bivariate generating function $W(z,u)=\sum_{n,d}w(n,d)z^nu^d$ is

$$W(z,u)=\frac{u z^2\,(S(z)-1)}{(1-zu)^2-(1-zu)(zu)^2\,(S(z)-1)}+\frac{z}{1-zu}.$$

2. For every $d\ge1$, $\lim_{n\to\infty}w(n,d)/w(n)=q(d)$, where $q$ is a probability law
   on the nonnegative integers with $q(0)=0$. For real $|u|<1$, its probability generating
   function is $Q(u)=\sum_d q(d)u^d=m_1(u)/m_2(u)$ with

$$m_1(u)=(-7+3\sqrt5)\,u,\qquad m_2(u)=-2-2(-3+\sqrt5)u+(-15+7\sqrt5)u^2+(22-10\sqrt5)u^3+2(-9+4\sqrt5)u^4.$$

3. With $\delta=\tfrac14\big(-1-\sqrt5+\sqrt{38+18\sqrt5}\big)\approx1.40$, the limit law has the tail

$$q(d)\sim\frac{C}{\delta}\,(d+1)\,\delta^{-(d+1)},$$

the shape of a discretized $\Gamma(\ln\delta,2)$ density, for a constant $C>0$. In particular the 5'–3' distance of a random structure stays bounded in probability as $n\to\infty$: the two ends of a long random RNA are close in the structure, as observed empirically for real RNAs.

For each integer $r\ge1$, an $r$-canonical structure has at least $r$ base pairs in every
maximal stack of consecutive nested arcs. Write $S_r$ and $W_r$ for the corresponding
length and distance-marked series, with the same empty-structure conventions. Then

$$W_r(z,u)=\frac{u z^{2r}\,(S_r(z)-1)}{(1-zu)^2(1-z^2+z^{2r})-(1-zu)\,u^2z^{2r}\,(S_r(z)-1)}+\frac{z}{1-zu},$$

which reduces to $W$ for $r=1$.

## Sources

- Hillary S. W. Han, Christian M. Reidys, "The 5'-3' distance of RNA secondary structures", arXiv:1104.3316 (2011): Section 2 (diagrams, distance, tableaux bijection), Section 3 (exact bivariate generating function theorem), Section 4 (singular expansion and transfer theorem), Section 5 (continuity theorem, limit theorem with $m_1,m_2$, Gamma-tail corollary), Section 6 (the $r$-canonical generating function) (not read; unverified). <https://doi.org/10.48550/arXiv.1104.3316> Published version: Journal of Computational Biology 19 (2012) 867–878 (not read; unverified), <https://doi.org/10.1089/cmb.2011.0301>.
