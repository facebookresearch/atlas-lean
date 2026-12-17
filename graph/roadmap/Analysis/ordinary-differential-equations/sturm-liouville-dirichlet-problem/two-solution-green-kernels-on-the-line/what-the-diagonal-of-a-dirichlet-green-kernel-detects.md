# What the diagonal of a Dirichlet Green kernel determines

Fix a finite interval $[a,b]$. Let $Lu=u''+p u'+q u$ with real $p\in C^1[a,b]$ and $q\in C[a,b]$. Impose $u(a)=u(b)=0$ and assume the homogeneous boundary problem has only the zero solution. Write $G(x,y)$ for the continuous Green kernel with respect to **ordinary** $dy$ such that $Lu=f$ is solved by $u(x)=\int_a^b G(x,y)f(y)\,dy$. The diagonal $d(x)=G(x,x)$ belongs to $C^2[a,b]$ and determines exactly the coefficient

$$
 Q=q-\tfrac12 p'-\tfrac14p^2,\qquad 4Qd^2=(d')^2-2d d''-1.
$$

At points where $d\ne0$ the identity recovers $Q$ by division. All zeros of $d$ are simple, including its endpoint zeros, with $|d'|=1$ there, so continuity recovers $Q$ at the zeros as well. Two such nonresonant problems on the same interval have identical diagonals if and only if they have the same $Q$. Thus the full diagonal, unlike the full two-variable kernel, does not in general distinguish the drift $p$ from the potential $q$.

## Depends on

- [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): coefficient and solution derivatives at the two ends mean their continuous one-sided extensions.
- [Green's kernel of the Dirichlet Laplacian on $[0, 1]$](../../green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md): the kernel is normalized by inversion against the unweighted forcing. The linked unit-interval example uses the opposite sign on the second derivative: our free kernel for $u^{\prime\prime}=f$ there is its negative.
- [Wronskian](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): for left and right solutions $l,r$ use $W=lr^\prime-l^\prime r$.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): put $F(x)=\tfrac12\int_a^x p(t)\,dt$. Direct differentiation gives $L(e^{-F}v)=e^{-F}(v^{\prime\prime}+Qv)$ and preserves the zero endpoint conditions. The reduced equation is therefore nonresonant as well. Its inverse kernel $K$ gives $G(x,y)=e^{F(y)-F(x)}K(x,y)$, whose diagonal is unchanged. For the reduced homogeneous equation solve $l(a)=r(b)=0$, $l^\prime(a)=r^\prime(b)=1$ by initial-value existence and uniqueness. Nonresonance implies independence.
- [Abel’s identity for solutions of a scalar linear equation](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/abel-identity-for-scalar-solutions.md): $W$ is a nonzero constant since the reduced equation has no first derivative term. Its product kernel is $K(x,y)=l(\min(x,y))r(\max(x,y))/W$: it is zero at the boundary and continuous where the two branches meet. Its right minus left spatial derivative at the source is $(lr^\prime-l^\prime r)/W=1$. Differentiating the two parts of its forcing integral now gives $v^{\prime\prime}+Qv=f$. In particular $d=lr/W$ is twice continuously differentiable, even though $K$ has a jump in its first spatial derivative across the diagonal.
- [Diagonal value of a two-solution Green kernel](kernel-self.md): on the diagonal differentiate the product in **both** arguments together: $Wd^\prime=l^\prime r+lr^\prime$ and $Wd^{\prime\prime}=2l^\prime r^\prime-2Qlr$. Subtracting the squares $(l^\prime r+lr^\prime)^2-(lr^\prime-l^\prime r)^2=4ll^\prime rr^\prime$ gives the identity with the constant one. At a zero it gives $(d^\prime)^2=1$ without any division, hence the nonzero set is dense and $Q$ extends uniquely to the zeros. Conversely, the diagonal of the reduced inverse depends only on $Q$. For example, for every constant drift $p=k$ take $q=k^2/4$: all reduce to the free equation and share $d(x)=(x-a)(x-b)/(b-a)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=251), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.A, (6.A.1)–(6.A.3), printed p. 239, and the Dirichlet Green construction (6.A.12)–(6.A.17), pp. 240–241. The book gives the endpoint-product formula. Removing the first derivative and identifying exactly what survives on its diagonal, including the reconstruction across zeros, are deductions.
