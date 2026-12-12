# Strategically stable set (Kohlberg-Mertens)

A strategically stable set in the sense of Kohlberg and Mertens is a minimal closed set of Nash equilibria that survives every small strategy perturbation: each slightly perturbed game has an equilibrium close to the set.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, pure-strategy sets $S_i$, mixed-strategy simplices $\Sigma_i=\Delta(S_i)$, and $\Sigma=\prod_i\Sigma_i$ with the Euclidean metric $d$. A strategy perturbation is a pair $(\varepsilon,\eta)$ of numbers $\varepsilon_i\in(0,1)$ and completely mixed strategies $\eta_i\in\Sigma_i$. The perturbed game $G(\varepsilon,\eta)$ has the same players and strategy sets as $G$, but a choice $\tau=(\tau_i)_i$ is evaluated in $G$ at the profile $\bigl((1-\varepsilon_i)\tau_i+\varepsilon_i\eta_i\bigr)_i$. By Nash's theorem every perturbed game has an equilibrium.

**Definition (Strategically stable set; Kohlberg–Mertens 1986).** A closed set $S$ of Nash equilibria of $G$ has property (P) if for every $\gamma>0$ there is $\delta>0$ such that every perturbed game $G(\varepsilon,\eta)$ with $\varepsilon_i\in(0,\delta)$ for all $i$ has a Nash equilibrium $\tau$ with

$$
\min_{\sigma\in S}d(\tau,\sigma)<\gamma.
$$

A set $S$ is strategically stable, or KM-stable, if it is minimal with respect to inclusion among nonempty closed sets of Nash equilibria of $G$ with property (P).

The whole Nash equilibrium set has property (P), by upper hemicontinuity of the equilibrium correspondence. The perturbations shrink each player's strategy set to a polytope in the relative interior of $\Sigma_i$, so stable sets are robust to every pattern of small trembles, not merely to some sequence of them as perfection requires.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Kohlberg, E., and Mertens, J.-F. (1986). On the strategic stability of equilibria. Econometrica 54, 1003-1037](https://doi.org/10.2307/1912320)
