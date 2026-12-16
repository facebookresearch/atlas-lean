# Aumann's axiomatization of the NTU value

Aumann characterized the Shapley NTU value correspondence on a domain of smooth games without side payments. The axioms combine features of the TU Shapley value and Nash bargaining.

**Setting.** Fix a finite player set $N$. An NTU game specifies a nonempty, convex, comprehensive proper set $V(S)\subseteq\mathbb R^S$ for every nonempty coalition $S$. The frontier of $V(N)$ is smooth (it has a unique supporting hyperplane at each frontier point) and has no two distinct coordinatewise comparable points. For each $S$, $V(S)$ embedded in $\mathbb R^N$ by zero extension is contained in a translate of $V(N)$. For $\lambda>0$ define $v_\lambda(S)=\sup_{y\in V(S)}\sum_{i\in S}\lambda_iy_i$ and $v_\lambda(\emptyset)=0$ when all the suprema are finite. A Shapley value is a feasible payoff in $\overline{V(N)}$ with $\lambda_i x_i=\mathrm{Sh}_i(v_\lambda)$ for such a $\lambda$. Let $\Phi(V)$ be the set of such points, and let $\Gamma$ consist of the games of this form for which $\Phi(V)\ne\emptyset$.

For a correspondence $\Psi$ on $\Gamma$ the axioms are:

- Nonemptiness: $\Psi(V)\ne\emptyset$.
- Efficiency: $\Psi(V)\subseteq\partial V(N)$.
- Conditional additivity: if $U,V,W\in\Gamma$ and $U=V+W$ coalitionwise, then $(\Psi(V)+\Psi(W))\cap\partial U(N)\subseteq\Psi(U)$.
- Unanimity: for the TU unanimity game on $T$, embedded as half-spaces $U_T(S)=\{y:\sum_{i\in S}y_i\le\mathbf 1_{\{T\subseteq S\}}\}$, one has $\Psi(U_T)=\{\mathbf 1_T/|T|\}$.
- Closure invariance: $\Psi(\overline V)=\Psi(V)$, with closure taken coalitionwise.
- Scale covariance: $\Psi(\alpha V)=\alpha\Psi(V)$ for positive coordinatewise scales $\alpha$.
- Independence of irrelevant alternatives: if $V,W\in\Gamma$, $V(N)\subseteq W(N)$, and $V(S)=W(S)$ for $S\ne N$, then $\Psi(W)\cap\partial V(N)\subseteq\Psi(V)$.

**Theorem (Aumann 1985).** $\Phi$ is the unique correspondence on $\Gamma$ satisfying these axioms.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Verify the axioms on the domain of games with a nonempty Shapley value set. Smoothness identifies a unique supporting normal at each frontier payoff.
- Represent TU games using half-spaces. On this subclass, the axioms force the Shapley value; for a smooth NTU game compare the grand feasible set with its supporting half-space after a scale change, using closure invariance and independence of irrelevant alternatives.

## Sources

- Aumann, R. J. (1985). An axiomatization of the non-transferable utility value. Econometrica 53, 599-612. [doi:10.2307/1911661](https://doi.org/10.2307/1911661)
