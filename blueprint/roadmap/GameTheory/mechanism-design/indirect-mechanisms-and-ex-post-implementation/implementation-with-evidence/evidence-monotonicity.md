# Evidence monotonicity

In an environment with evidence, a social choice function $f : \Theta \to A$ is *evidence-monotonic* if there is a map $e^* : \Theta \to E$ such that (i) $e^*(\theta) \in E^\ell(\theta, f(\theta))$ for every $\theta$, and (ii) for all $\theta, \theta'$: if for every agent $i$, outcome $a$ and evidence $e_i'$,

$$U_i(f(\theta), e^*_i(\theta), \theta) \ge U_i(a, e_i', \theta) \implies U_i(f(\theta), e^*_i(\theta), \theta') \ge U_i(a, e_i', \theta'),$$

then $f(\theta) = f(\theta')$. With separable preferences, $f$ is *Maskin-monotonic* (the state-based form; the voting-profile form is [Maskin monotonicity and single-voter monotonicity](../../../social-choice/monotonicity-and-the-gibbard-satterthwaite-reduction/maskin-monotonicity-and-single-voter-monotonicity.md)) if for all $\theta, \theta'$, whenever $u_i(f(\theta),\theta) \ge u_i(a,\theta)$ implies $u_i(f(\theta),\theta') \ge u_i(a,\theta')$ for every $i$ and $a$, then $f(\theta) = f(\theta')$.

## Depends on

- [Mechanisms with evidence and Nash implementation](mechanisms-with-evidence-and-nash-implementation.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 3, Definitions 3–4 (pp. 331–332).
