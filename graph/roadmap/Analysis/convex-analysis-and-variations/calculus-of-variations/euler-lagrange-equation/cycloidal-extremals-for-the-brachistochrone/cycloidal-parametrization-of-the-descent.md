# Cycloidal parametrization of the descent

Let $u\in C([0,a])$ be positive and $C^2$ in $(0,a)$, solve the stationary descent equation there, and have $u(0)=0$, $u(a)=b$. Its graph is a cycloidal arc with parametrization

$$
x(t)=k(t-\sin t),\qquad y(t)=k(1-\cos t),\qquad 0\le t\le T.
$$

Here $t$ is the curve parameter, and $k=1/(4gc^2)>0$, where $c$ is the constant value of $u'L_{u'}-L$ for the travel-time integrand $L(u,u')=\sqrt{(1+(u')^2)/(2gu)}$. For the terminal point $(a,b)$ the two endpoint equations are $k(T-\sin T)=a$ and $k(1-\cos T)=b$.

## Depends on

- [Stationary equation for descent time](stationary-equation-for-descent-time.md)
- [Descent time for a frictionless bead](descent-time-for-a-frictionless-bead.md)
- [Partial derivative of the Lagrangian in velocity](../lagrangian-partial-v.md)

## Proof depends on

- [First integral for a stationary descent](first-integral-for-a-stationary-descent.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Expansion

Attach the substitution $y=k(1-\cos t)$ into the first integral, the resulting equation for $dx/dt$, and the integration from the origin in Example 13.38, p. 415.

## Sources

- Peter J. Olver, [*The Calculus of Variations*](https://www-users.cse.umn.edu/~olver/ln_/cv.pdf) (lecture notes, version dated 21 Mar 2021), §3 "The Brachistochrone Problem", derivation and (3.30), p. 16.
- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, Chapter 13, World Scientific, 2001, §13.7, Example 13.38, pp. 414–415, parametrization of the solution of (13.70) and the two final endpoint equations. (not read; unverified)
