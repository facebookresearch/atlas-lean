# Vanishing of the entire one-ray comparison

**Lemma (Teschl, §9.4, proof of Theorem 9.21, pp. 240–241).** For $j=0,1$, let $A_j$ be a separated self-adjoint realization of $-u''+q_j u$ on $(a,b)$ with real locally integrable potential $q_j$ and regular left endpoint $a$. Both realizations have left boundary condition $\cos\alpha\,u(a)-\sin\alpha\,u'(a)=0$ for the same real angle $\alpha$. Let $s_j(z,x)$ and $c_j(z,x)$ solve $-u''+q_j u=zu$ in the variable $x$, with initial value and derivative at $a$ given by $(\sin\alpha,\cos\alpha)$ and $(\cos\alpha,-\sin\alpha)$, respectively. For $z\in\mathbb C\setminus\mathbb R$, let $m_j(z)$ denote the Weyl coefficient chosen so that $c_j(z,\cdot)+m_j(z)s_j(z,\cdot)$ is square integrable near $b$ and satisfies the right endpoint condition if required. Write $v_j(z,x)=c_j(z,x)+m_j(z)s_j(z,x)$ for this right Weyl solution. Fix $d\in(a,b)$. Suppose that, along one nonreal ray $z=te^{i\theta}$ as $t\to\infty$, with $\kappa=\sqrt{-z}$ chosen to have positive real part,

$$m_1(z)-m_0(z)=o\bigl(e^{-2(d-a)\operatorname{Re}\kappa}\bigr).$$

Then $s_1(z,x)c_0(z,x)=s_0(z,x)c_1(z,x)$ for every $z\in\mathbb C$ and every $x\in(a,d)$.

## Proof

Fix $x\in(a,d)$ and set $F_x(z)=s_1(z,x)c_0(z,x)-s_0(z,x)c_1(z,x)$. The locally uniformly convergent Volterra series of Theorem 9.1 makes both left solutions entire in $z$, so $F_x$ is entire. By (9.76)–(9.77), $|F_x(z)|\le C_x\exp(2(x-a)\sqrt{|z|})$ for a constant $C_x$ independent of $z$.

On the given ray, the two $s_j$ have the same leading term: it is $\tfrac12\sin\alpha\,e^{\kappa(x-a)}$ if $\sin\alpha\ne0$, and $\tfrac{\cos\alpha}{2\kappa}e^{\kappa(x-a)}$ otherwise. Thus $s_1/s_0\to1$. Since the diagonal Green kernel is $G_j(z,x,x)=s_j(z,x)v_j(z,x)=O(|\kappa|^{-1})$ by (9.81), both $s_1v_0$ and $s_0v_1$ tend to zero. The identity

$$F_x=s_1v_0-s_0v_1+(m_1-m_0)s_0s_1$$

now gives $F_x\to0$ on that ray: $s_0s_1=O(e^{2(x-a)\operatorname{Re}\kappa})$ and $x<d$. The initial data and potentials are real, so uniqueness gives $F_x(\overline z)=\overline{F_x(z)}$ and the same decay on the conjugate ray. These two rays bound sectors whose openings $\omega$ are each less than $2\pi$. On each sector the growth exponent $1/2$ is strictly less than $\pi/\omega$, so the Phragmén–Lindelöf step in the proof of Theorem 9.21 makes $F_x$ bounded there. Liouville’s theorem makes the bounded entire function constant, and its ray limit makes the constant zero.

## Depends on

- [High-energy comparison for the left fundamental pair](high-energy-comparison-for-the-left-fundamental-pair.md)
- [Diagonal Green asymptotic at an interior cut](diagonal-green-asymptotic-at-an-interior-cut.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [An entire function of sublinear growth is constant](../../../../complex-analysis/entire-functions/liouville-type-theorems/exists-const-of-differentiable-of-tendst.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=252), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, Theorem 9.1 and proof, pp. 218–219; §9.4, (9.76)–(9.77), pp. 238–239, (9.81) and Corollary 9.20, p. 240, and proof of Theorem 9.21, pp. 240–241.
