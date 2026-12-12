# Planar obstruction to a radial travelling-profile formula

Fix a speed $c>0$. For a twice continuously differentiable profile $\phi:\mathbb R\to\mathbb R$, put $W(r,t)=\phi(r-ct)-\phi(-r-ct)$ for $r>0$. For three spatial dimensions, $u=W/r$ solves the radial wave equation away from the center. In two spatial dimensions there is no exponent $\alpha\in\mathbb R$ for which **every** such profile gives a solution $u=r^\alpha W$ of

$$u_{tt}=c^2\bigl(u_{rr}+r^{-1}u_r\bigr)\qquad(r>0).$$

This rules out a formula with an arbitrary travelling profile. It does not rule out individual choices of $\phi$ for which the expression happens to solve the equation.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): two continuous derivatives of the profile suffice away from the center.
- [Classical solution of the Cauchy problem for the wave equation on the line](classical-solution-of-the-wave-equation-on-the-line.md): the numerator is a difference of oppositely travelling one-dimensional waves; the time change $t\mapsto ct$ gives speed $c$.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): on the real line the chain rule gives $W_{tt}=c^2W_{rr}$. In dimension two the residual after inserting $r^\alpha W$ is $-c^2[(2\alpha+1)r^{\alpha-1}W_r+\alpha^2r^{\alpha-2}W]$. Independent values of $W_r$ and $W$ would require both $2\alpha+1=0$ and $\alpha^2=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=298), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.6, pp. 287–288, the three-dimensional reduction (9.1.24)–(9.1.25) and the immediately following comparison with dimension two. The planar radial Laplacian is the radial specialization of (6.3.3), §6.3.1, p. 219. The arbitrary-profile quantifier and residual test clarify the scope of the planar comparison.
