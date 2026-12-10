# The differential of a nonlinear ODE with respect to its initial data

Solve a differential equation from time $t$ to time $s$. How much does the answer change if the starting state moves by $h$? To first order there is no need to solve a second nonlinear equation: solve one **linear equation along the original trajectory** and apply its solution operator to $h$. This works in a Banach space and does not require a time derivative of the vector field.

Let $E$ be a real Banach space, $U\subset\mathbb R\times E$ open and $f:U\to E$ continuous. Assume that the partial derivative $\partial_2f$ of $f$ in the state variable exists and is continuous from $U$ to $\mathcal L(E,E)$ with its operator norm. For $(t,x)\in U$, let $u_{t,x}$ be the maximal solution of $u'(r)=f(r,u(r))$, $u(t)=x$, on the open interval $I_{t,x}$. Write

\[
 D=\{(s,t,x):(t,x)\in U,\ s\in I_{t,x}\},\qquad R(s,t,x)=u_{t,x}(s).
\]

**First variation.** The set $D$ is open and $R:D\to E$ is $C^1$. For fixed $(t,x)$, let $Y$ be the unique maximal solution of the linear operator equation

\[
 Y'(\sigma)=\partial_2f(\sigma,R(\sigma,t,x))\circ Y(\sigma),\qquad Y(t)=\operatorname{id}_E,
\]

which is defined on all of $I_{t,x}$. Then the partial derivatives of $R$ at $(s,t,x)\in D$ are

\[
 \partial_1R(s,t,x)=f(s,R(s,t,x)),\qquad \partial_3R(s,t,x)=Y(s),\qquad \partial_2R(s,t,x)=-\partial_3R(s,t,x)\cdot f(t,x).
\]

So $Y(s)$ carries a perturbation at the **starting** state to a perturbation at the **observed** state, and the entire differential, on increments $(a,b,h)$ of $(s,t,x)$, is

\[
 DR(s,t,x)[a,b,h]=a\,f(s,R(s,t,x))+Y(s)\big[h-b\,f(t,x)\big].
\]

The two velocities are evaluated at different ends of the trajectory. Changing the observation time adds the terminal velocity; delaying the start subtracts the initial velocity transported to the end.

**Why the linearisation is valid.** Choose a compact interval $K\subset I_{t,x}$ containing $s,t$ in its interior, and put $u=u_{t,x}$. By continuity, the local Lipschitz property in the state and compactness, some open neighbourhood $W$ of the graph of $u$ over $K$ lies in $U$, with a bound $M$ for $\|f\|$ on $W$ and a constant $k$ such that each $f(r,\cdot)$ is $k$-Lipschitz on $W$.

A solution starting at $(\tau,z)$ near $(t,x)$ differs from $u$ at time $\tau$ by at most $\|z-x\|+M|\tau-t|$. Grönwall's lemma multiplies that discrepancy by at most $e^{k\ell(K)}$, where $\ell(K)$ is the length of $K$, while the solution stays in $W$. Choose the initial discrepancy small enough to keep it in $W$. The solution cannot stop in the interior of $K$: bounded speed gives a limit at a finite endpoint, in $U$, where it extends. Thus nearby initial data reach a common neighbourhood of $s$. This proves openness of $D$ and, by the same estimate, that $R$ is locally Lipschitz.

Now keep $t$ fixed and set $w(\sigma)=R(\sigma,t,x+h)-R(\sigma,t,x)-Y(\sigma)h$. With $A(\sigma)=\partial_2f(\sigma,R(\sigma,t,x))$, the mean value inequality along each state segment, and the uniform continuity of $\partial_2f$ near the compact graph, bound $\|w'(\sigma)-A(\sigma)w(\sigma)\|$ by $\epsilon\|R(\sigma,t,x+h)-R(\sigma,t,x)\|\le\epsilon M'\|h\|$ on $K$ for small $h$. Since $w(t)=0$, Grönwall's lemma gives $w(s)=o(\|h\|)$: Fréchet, not just directional, differentiability. The solution $Y$ depends continuously on $(t,x)$ by continuous dependence on parameters. The starting-time derivative follows from $R(\tau,s,R(s,\tau,x))=x$ by the implicit function theorem. The three partial derivatives are continuous, so $R$ is $C^1$.

For an autonomous field $f(r,y)=X(y)$, with $X$ of class $C^1$ on an open subset of $E$, $R(s,t,x)=\phi_{s-t}(x)$ for the local flow $\phi$. The local flow preserves $X$: $D\phi_q(x)X(x)=X(\phi_q(x))$ whenever $q\in I_{0,x}$. Neither this identity nor first variation asserts that a trajectory exists for all time.

## Expansion

Derived here, not stated by the cited sources:

- The starting-time derivative can be obtained without the implicit function theorem. Uniqueness gives $R(s,t+b,x)=R(s,t,R(t,t+b,x))$ for small $b$. Integrating backwards to the old start gives $R(t,t+b,x)=x-b f(t,x)+o(|b|)$ by continuity. Applying the state differential yields the minus sign above without assuming differentiability in the starting time.
- Joint operator-norm continuity of the state derivative can also be read in elapsed time $q=\sigma-t$: the coefficient is $\partial_2f(t+q,R(t+q,t,x))$, jointly continuous on a common compact time interval and for nearby data, and the linear solution operator then has the **fixed** initial time $q=0$.
- In the autonomous case, comparing the two time derivatives of $R(s,t,x)=\phi_{s-t}(x)$, the first equal to $X(\phi_{s-t}(x))$ and the second to $-D\phi_{s-t}(x)X(x)$, gives the flow identity again.
- The argument uses only the compactness of the time interval $K$ and of the graph over it: no ball in $E$ needs to be compact.
- The page [Differentiability in the initial point](has-fderiv-at-solutions-initial.md) states the finite-dimensional autonomous case of the state derivative, not the Banach extension above.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [The linear solution operator](linear-solution-operator.md)

## Proof depends on

- [Convergence of Picard iterates for a globally state-Lipschitz field](../picard-iteration/picard-iterates-converge.md)
- [Grönwall’s integral inequality](../gronwall-inequality/gronwall-inequality-integral-form.md)
- [Maximal solutions for locally state-Lipschitz equations](../maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)
- [Existence and uniqueness for a continuous linear equation in a Banach space](../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Joint operator-norm continuity on a compact time interval](continuous-on-linear-solution-operator.md)
- [Identity at the initial time](linear-solution-operator-self.md)
- [The operator differential equation](has-deriv-at-linear-solution-operator.md)

## Sources

- F. Paulin, *Topologie, analyse et calcul différentiel*, version préliminaire, ENS, 2008–2009: [§7.5, Théorème 7.21 (1) and (3)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=255), pp. 255–258, with the proof of openness and of the local Lipschitz property, pp. 265–266; [Lemme 7.29](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=268) and its proof, pp. 268–270; [§7.6, Théorème 7.30 (3)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=273) and its proof, pp. 273–274.
