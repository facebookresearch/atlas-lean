# On-policy pi-bisimulation metric and policy-value Lipschitz bound

Replacing the maximization over all actions by a fixed stationary policy $\pi$ defines Castro's $\pi$-bisimulation metric $d^\pi$, which exists uniquely for $\gamma \in [0, 1)$ and bounds $|V^\pi(s) - V^\pi(t)| \le d^\pi(s, t)$.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be a finite Markov decision process with $\gamma \in [0, 1)$, and let $\pi$ be a stationary stochastic policy on $\mathcal{M}$. Define the policy-averaged reward $r^\pi(s) = \sum_{a \in A} \pi(a \mid s)\, r(s, a)$ and transition kernel $P^\pi(s' \mid s) = \sum_{a \in A} \pi(a \mid s)\, P(s' \mid s, a)$.

Consider the on-policy operator $F^\pi$ on bounded pseudometrics on $S$ defined by

$$
F^\pi(d)(s, t) = |r^\pi(s) - r^\pi(t)| + \gamma\, W_{1, d}\bigl(P^\pi(\cdot \mid s),\, P^\pi(\cdot \mid t)\bigr).
$$

Then (Castro, AAAI 2020, Theorems 1–2):

1. **Unique fixed point.** $F^\pi$ is a $\gamma$-contraction in $\|\cdot\|_\infty$ on bounded pseudometrics on $S$ and therefore admits a unique fixed point $d^\pi$, called the **$\pi$-bisimulation pseudometric**.
2. **Policy-value bound.** For all $s, t \in S$, $|V^\pi(s) - V^\pi(t)| \le d^\pi(s, t)$.
3. **Deterministic simplification.** When both $\pi$ and $P$ are deterministic ($P^\pi(\cdot \mid s) = \delta_{f(s)}$), the Wasserstein term collapses to $d(f(s), f(t))$, giving the linear fixed-point system $d^\pi(s, t) = |r^\pi(s) - r^\pi(t)| + \gamma\, d^\pi(f(s), f(t))$.

## Depends on

- [Kantorovich lifting and Ferns–Panangaden–Precup bisimulation operator](kantorovich-lifting-operator-on-pseudometrics.md)
- [Optimal value functions are Lipschitz in the bisimulation metric](optimal-value-lipschitz-in-bisimulation-metric.md)

## Proof depends on

- [Existence and uniqueness of the Ferns–Panangaden–Precup bisimulation metric](bisimulation-operator-banach-fixed-point.md)
- [Optimal value functions are Lipschitz in the bisimulation metric](optimal-value-lipschitz-in-bisimulation-metric.md)

## Sources

- P. S. Castro, *Scalable methods for computing state similarity in deterministic Markov decision processes*, Proceedings of the AAAI Conference on Artificial Intelligence 34(6) (2020), 10069–10076, Theorems 1–2 and Section 4 (deterministic simplification). <https://doi.org/10.1609/aaai.v34i06.6564>
