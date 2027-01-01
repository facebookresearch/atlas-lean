# Weyl coefficient comparison at a non-Dirichlet cut

**Lemma (Teschl, §9.4, (9.83) and the direct implication of Theorem 9.21, p. 240, non-Dirichlet case).** For $j=0,1$, let $A_j$ be a separated self-adjoint realization of $-u''+q_j u$ on $(a,b)$ with real locally integrable potential $q_j$ and regular left endpoint $a$. Use a common real angle $\alpha$ with $\sin\alpha\ne0$ and left condition $\cos\alpha\,u(a)-\sin\alpha\,u'(a)=0$. Let $s_j(z,x)$ and $c_j(z,x)$ solve $-u''+q_j u=zu$ in the variable $x$, with initial value and derivative at $a$ given by $(\sin\alpha,\cos\alpha)$ and $(\cos\alpha,-\sin\alpha)$, respectively. For $z\in\mathbb C\setminus\mathbb R$, let $m_j(z)$ be the Weyl coefficient for which $c_j(z,\cdot)+m_j(z)s_j(z,\cdot)$ is square integrable near $b$ and satisfies the right endpoint condition if required. If $q_0=q_1$ almost everywhere on $(a,d)$ for some $d\in(a,b)$, then along each fixed nonreal ray $z=te^{i\theta}$, as $t\to\infty$, with $\kappa=\sqrt{-z}$ chosen to have positive real part,

$$m_1(z)-m_0(z)=O\bigl(|\kappa|^{-1}e^{-2(d-a)\operatorname{Re}\kappa}\bigr).$$

## Proof

By uniqueness for the initial-value problem, both left pairs coincide up to the cut $d$, including at $d$ by continuity. Equations (9.76)–(9.77) give $s_j(z,d)=\tfrac12\sin\alpha\,e^{\kappa(d-a)}(1+O(|\kappa|^{-1}))$ on the ray. For the resolvent kernel $G_j$, the diagonal identity used in Corollary 9.20 gives

$$m_j(z)+\frac{c_j(z,d)}{s_j(z,d)}=\frac{G_j(z,d,d)}{s_j(z,d)^2}.$$

The diagonal estimate bounds the right side by the stated order. Subtraction cancels the common quotient $c_j/s_j$ and proves the estimate.

## Depends on

- [High-energy comparison for the left fundamental pair](high-energy-comparison-for-the-left-fundamental-pair.md)
- [Diagonal Green asymptotic at an interior cut](diagonal-green-asymptotic-at-an-interior-cut.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=252), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, Theorem 9.1, pp. 218–219; §9.4, (9.76)–(9.77), pp. 238–239, and Corollary 9.20, (9.81) and (9.83), and the direct implication in the proof of Theorem 9.21, p. 240.
