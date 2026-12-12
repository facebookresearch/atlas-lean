# Kreps-Ramey: consistency does not imply structural consistency

Kreps and Ramey show that Kreps-Wilson consistency of beliefs is strictly weaker than structural consistency: some sequential equilibria have beliefs that no single alternative strategy profile can generate at an information set.

**Setting.** Let $\Gamma$ be a finite extensive-form game with perfect recall: a finite tree with chance moves of fixed positive probabilities, information sets partitioning the decision nodes of each player, and terminal payoffs. A behavior strategy assigns to each information set a probability distribution over its actions. An assessment $(b,\mu)$ is a behavior profile with a system of beliefs $\mu$ giving a probability distribution on each information set. It is consistent (Kreps–Wilson) if it is the limit of pairs $(b^k,\mu^k)$ with $b^k$ completely mixed and $\mu^k$ derived from $b^k$ by Bayes' rule, and a sequential equilibrium if it is consistent and $b$ is sequentially rational given $\mu$ at every information set. An assessment $(b,\mu)$ is structurally consistent if for every information set $h$ there is a behavior profile $b^h$ that reaches $h$ with positive probability and whose conditional distribution on the nodes of $h$, computed by Bayes' rule, equals $\mu(h)$:

$$
\mu(h)(x)=\frac{\Pr_{b^h}(x)}{\Pr_{b^h}(h)}\quad\text{for all nodes }x\in h,\qquad\Pr_{b^h}(h)>0.
$$

**Theorem (Kreps–Ramey 1987).** There is a finite extensive game with perfect recall having a sequential equilibrium $(b,\mu)$ that is not structurally consistent. Hence Kreps–Wilson consistency does not imply structural consistency.

The example has an information set whose consistent beliefs arise only as limits of tremble sequences that correlate deviations at different earlier information sets in a way no single profile reproduces.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Kreps, D. M., and Ramey, G. (1987). Structural consistency, consistency, and sequential rationality. Econometrica 55, 1331-1348](https://doi.org/10.2307/1913559)
