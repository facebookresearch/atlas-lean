# Dufour impossibility theorem: confidence sets must be unbounded

If a parameter can drift to infinity along models whose distributions converge to a limit, every valid confidence set must be unbounded with high probability at that limit; Wald-type intervals, bounded with probability one, therefore have true confidence level zero.

**Setting.** Let $\{P_\theta:\theta\in\Theta\}$ be a statistical model for data $X$ and $\phi=g(\theta)\in\mathbb R$ a parameter of interest. A confidence set $C(X)\subseteq\mathbb R$ has level $1-\alpha$ if $P_\theta(g(\theta)\in C(X))\ge1-\alpha$ for every $\theta\in\Theta$. Suppose there are $\theta_k\in\Theta$ and a distribution $P_*$ with $\|P_{\theta_k}-P_*\|_{\mathrm{TV}}\to0$ and $|g(\theta_k)|\to\infty$ (the parameter is locally almost unidentified at $P_*$).

**Theorem (Dufour 1997; Gleser and Hwang 1987).** Every confidence set of level $1-\alpha$ satisfies

$$
P_*\bigl(C(X)\text{ is unbounded}\bigr)\ \ge\ 1-\alpha .
$$

In particular, if $P_*=P_{\theta_0}$ for some $\theta_0\in\Theta$, then $C(X)$ is unbounded with probability at least $1-\alpha$ under $\theta_0$, and any set that is bounded with probability one under every $P_\theta$, such as a Wald interval, has $\inf_\theta P_\theta(g(\theta)\in C(X))=0$.

**Example.** In the linear instrumental-variables model, the structural coefficient is not identified when the first-stage coefficient vector is zero, and the hypothesis holds at that point.

**Proof.** For $M>0$ let $B_M=\{C(X)\subseteq[-M,M]\}$. Once $|g(\theta_k)|>M$, coverage forces $P_{\theta_k}(B_M^c)\ge1-\alpha$, so $P_*(B_M^c)\ge1-\alpha$ by total-variation convergence. The events $B_M^c$ decrease to the event that $C(X)$ is unbounded, and continuity of probability gives the bound.

## Depends on

None.

## Proof depends on

None.

## Sources

- J.-M. Dufour (1997). [Some Impossibility Theorems in Econometrics With Applications to Structural and Dynamic Models](https://doi.org/10.2307/2171740). *Econometrica* 65, 1365.
- L. J. Gleser, J. T. Hwang (1987). [The Nonexistence of 100(1 - α)% Confidence Sets of Finite Expected Diameter in Errors-in-Variables and Related Models](https://doi.org/10.1214/aos/1176350597). *The Annals of Statistics* 15, 1351-1362.
