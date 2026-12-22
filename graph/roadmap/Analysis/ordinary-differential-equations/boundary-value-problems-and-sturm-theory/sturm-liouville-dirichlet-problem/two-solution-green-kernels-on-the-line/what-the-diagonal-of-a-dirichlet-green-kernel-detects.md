# What the diagonal of a Dirichlet Green kernel determines

Fix a finite interval $[a,b]$. Let $Lu=u''+p u'+q u$ with real $p\in C^1[a,b]$ and $q\in C[a,b]$. Impose $u(a)=u(b)=0$ and assume the homogeneous boundary problem has only the zero solution. Derivatives at $a$ and $b$ are one-sided, the continuous extensions of the interior derivatives. Write $G(x,y)$ for the continuous Green kernel with respect to **ordinary** $dy$ such that $Lu=f$ is solved by $u(x)=\int_a^b G(x,y)f(y)\,dy$; it satisfies the definition of the classical Dirichlet Green function of $L$, read with $[a,b]$ in place of $[0,1]$ and leading coefficient $1$. The diagonal $d(x)=G(x,x)$ belongs to $C^2[a,b]$ and determines exactly the coefficient

$$
 Q=q-\tfrac12 p'-\tfrac14p^2,\qquad 4Qd^2=(d')^2-2d d''-1.
$$

At points where $d\ne0$ the identity recovers $Q$ by division. All zeros of $d$ are simple, including its endpoint zeros, with $|d'|=1$ there, so continuity recovers $Q$ at the zeros as well. Two such nonresonant problems on the same interval have identical diagonals if and only if they have the same $Q$. Thus the full diagonal, unlike the full two-variable kernel, does not in general distinguish the drift $p$ from the potential $q$.

## Depends on

- [Continuous derivatives up to the boundary](../../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md)
- [Dirichlet realization of a second-order ordinary differential expression](../green-functions-for-dirichlet-problems/second-order-dirichlet-realization.md)
- [Classical Green function for a second-order Dirichlet problem](../green-functions-for-dirichlet-problems/classical-dirichlet-green-function.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)
- [Independence of solutions vanishing at opposite endpoints](../green-functions-for-dirichlet-problems/independence-at-opposite-endpoints.md)
- [Two-solution formula for the Dirichlet Green function](../green-functions-for-dirichlet-problems/two-solution-dirichlet-green-formula.md)
- [Abel’s identity for solutions of a scalar linear equation](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/abel-identity-for-scalar-solutions.md)

## Expansion

A good expansion links:

- A page defining the reduced coefficient $Q=q-\tfrac12 p'-\tfrac14 p^2$ of $u''+pu'+qu$.
- Removal of the first-derivative term: with $F'=p/2$, $L(e^{-F}v)=e^{-F}(v''+Qv)$, so $L$ is nonresonant exactly when $v''+Qv$ is.
- Uniqueness of the kernel: two continuous kernels that both solve the nonresonant Dirichlet problem for every continuous right-hand side are equal.
- The diagonal identity: if $l,r$ solve $v''+Qv=0$ with Wronskian $W\ne0$, then $d=lr/W$ satisfies $4Qd^2=(d')^2-2dd''-1$.
- Simple zeros: a $C^2$ solution $d$ of that identity with continuous $Q$ has $|d'|=1$ at each zero, so $d$ determines $Q$ on $[a,b]$.
- The full kernel determines both coefficients: two nonresonant problems with the same Green kernel have the same $p$ and $q$.
- [Diagonal value of a two-solution Green kernel](kernel-self.md)
- [Derivative jump of the Green kernel at the diagonal](deriv-within-kernel-jump.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=249), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.A, (6.A.1)–(6.A.3), printed p. 239, and (6.A.12)–(6.A.17), pp. 240–241, for the setting: the second-order linear equation, the Wronskian of two solutions, and the Dirichlet problem with its Green kernel.

- V. Batchenko and F. Gesztesy, *On the spectrum of Schrödinger operators with quasi-periodic algebro-geometric KdV potentials*, J. Anal. Math. 95 (2005), 333–387, Lemma 3.1, (3.2), and Lemma 3.2, (3.5), pp. 12–13 of arXiv:math/0312200v1. Their product of solutions divided by the Wronskian is the diagonal here; setting the spectral parameter to zero and the potential to $-Q$ gives its nonlinear identity. Removing the drift, recovering $Q$ at simple zeros, classifying equal diagonals and comparing full kernels are derived here.

## Related topics

- [Green's kernel of the Dirichlet Laplacian on $[0, 1]$](../../green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md)
