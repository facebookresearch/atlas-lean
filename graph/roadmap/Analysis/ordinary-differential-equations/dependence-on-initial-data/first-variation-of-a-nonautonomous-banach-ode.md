# The differential of a nonlinear ODE with respect to its initial data

Solve a differential equation from time $t$ to time $s$. How much does the answer change if the starting state moves by $h$? To first order there is no need to solve a second nonlinear equation: solve one **linear equation along the original trajectory** and apply its solution operator to $h$. This works in a Banach space and does not require a time derivative of the vector field.

Let $E$ be a real Banach space, $U\subset\mathbb R\times E$ open and $f:U\to E$ continuous. Assume that the partial derivative $\partial_2f$ of $f$ in the state variable exists and is continuous from $U$ to $\mathcal L(E,E)$ with its operator norm. For $(t,x)\in U$, let $u_{t,x}$ be the maximal solution of $u'(r)=f(r,u(r))$, $u(t)=x$, on the open interval $I_{t,x}$. Write

$$
 D=\{(s,t,x):(t,x)\in U,\ s\in I_{t,x}\},\qquad R(s,t,x)=u_{t,x}(s).
$$

**First variation.** The set $D$ is open and $R:D\to E$ is $C^1$. For fixed $(t,x)$, let $Y$ be the unique maximal solution of the linear operator equation

$$
 Y'(\sigma)=\partial_2f(\sigma,R(\sigma,t,x))\circ Y(\sigma),\qquad Y(t)=\operatorname{id}_E,
$$

which is defined on all of $I_{t,x}$. Then the partial derivatives of $R$ at $(s,t,x)\in D$ are

$$
 \partial_1R(s,t,x)=f(s,R(s,t,x)),\qquad \partial_3R(s,t,x)=Y(s),\qquad \partial_2R(s,t,x)=-\partial_3R(s,t,x)\cdot f(t,x).
$$

So $Y(s)$ carries a perturbation at the **starting** state to a perturbation at the **observed** state, and the entire differential, on increments $(a,b,h)$ of $(s,t,x)$, is

$$
 DR(s,t,x)[a,b,h]=a\,f(s,R(s,t,x))+Y(s)\big[h-b\,f(t,x)\big].
$$

The two velocities are evaluated at different ends of the trajectory. Changing the observation time adds the terminal velocity; delaying the start subtracts the initial velocity transported to the end.

In the autonomous case, let $U=\mathbb R\times V$ with $V\subset E$ open and $f(r,y)=X(y)$ for a $C^1$ field $X:V\to E$. Write $\phi_q(x)=R(q,0,x)$. Then $I_{t,x}=t+I_{0,x}$ and $R(s,t,x)=\phi_{s-t}(x)$ for $s\in I_{t,x}$. The local flow preserves $X$: $D\phi_q(x)X(x)=X(\phi_q(x))$ for $q\in I_{0,x}$. Neither this identity nor first variation asserts that a trajectory exists for all time.

## Related result

The page [Differentiability in the initial point](has-fderiv-at-solutions-initial.md) states the finite-dimensional autonomous case of the state derivative, not the Banach extension above.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [The linear solution operator](linear-solution-operator.md)

## Proof depends on

- [Local Picard–Lindelöf existence on a closed ball](../../complex-analysis/geometric-function-theory/loewner-equation/local-existence-and-uniqueness-for-the-chordal-l/picard-exists-ball.md)
- [Grönwall’s integral inequality](../gronwall-inequality/gronwall-inequality-integral-form.md)
- [Maximal solutions for locally state-Lipschitz equations](../maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)
- [Existence and uniqueness for a continuous linear equation in a Banach space](../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Joint operator-norm continuity on a compact time interval](continuous-on-linear-solution-operator.md)
- [Identity at the initial time](linear-solution-operator-self.md)
- [The operator differential equation](has-deriv-at-linear-solution-operator.md)

## Sources

- Frédéric Paulin, [*Topologie, analyse et calcul différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf), version préliminaire, ENS, 2008–2009: [§7.5, Théorème 7.21(1),(3), pp. 255–258](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=257) (maximal solutions, their open domain and regularity); [Lemme 7.29, pp. 268–270](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=268) (the three partial derivatives); [Proposition 7.6(1),(2), p. 240](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=240) (the total differential on a product is the sum of its partial differentials); and [Théorème 7.30(3), pp. 273–274](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=273) (the autonomous flow identity). The proof uses the Banach implicit function theorem ([Théorème 7.16, p. 251](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=251)), parameter dependence ([Proposition 7.27, p. 264](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=264)) and the estimates on [pp. 265–266](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=265).
