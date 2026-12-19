# Diagonal Green asymptotic at an interior cut

**Lemma (Teschl, §9.4, Corollary 9.20, diagonal case of (9.81), p. 240).** Let $A$ be a separated self-adjoint realization of $-u''+qu$ in $L^2(a,b)$, where $q$ is real and locally integrable and $a$ is regular. Write $G(z,x,y)$ for the canonical continuous Green kernel of $(A-z)^{-1}$ built from the two endpoint solutions. For each fixed $x\in(a,b)$ and each fixed nonreal ray $z=te^{i\theta}$, $t\to\infty$, put $\kappa=\sqrt{-z}$ with $\operatorname{Re}\kappa>0$. Then

$$G(z,x,x)=\frac{1}{2\kappa}\bigl(1+O(|\kappa|^{-1})\bigr).$$

## Proof

Let $u_a(z,\cdot)$ and $u_b(z,\cdot)$ be nontrivial solutions of $-u''+qu=zu$. Choose $u_a$ to satisfy the left endpoint condition and $u_b$ to be square integrable near $b$ and to satisfy the right endpoint condition if required. The ratios $m_a=-u_a'(z,x)/u_a(z,x)$ and $m_b=u_b'(z,x)/u_b(z,x)$ are the Weyl coefficients for the restrictions to $(a,x)$ and $(x,b)$, respectively, each with a Dirichlet boundary condition at $x$. The diagonal resolvent formula in the proof of Corollary 9.20 gives $G(z,x,x)=-1/(m_a+m_b)$. The Dirichlet case of (9.80), applied to the two subintervals with the left subinterval oriented from $x$ toward $a$, gives $m_a=-\kappa+O(1)$ and $m_b=-\kappa+O(1)$. Inverting their sum gives the claimed asymptotic.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=251), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.4, Lemma 9.19, (9.80), p. 239, and Corollary 9.20 and proof, diagonal case of (9.81), p. 240.
