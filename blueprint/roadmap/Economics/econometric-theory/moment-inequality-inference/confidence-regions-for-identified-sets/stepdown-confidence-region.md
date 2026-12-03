# Familywise error rate and the step-down confidence region for an identified set

Let $\Theta$ be a parameter space, $P$ the distribution of the data $X_1, \dots, X_n$, and $\Theta_0(P) \subseteq \Theta$ the identified set (for a model defined by a population objective function $Q(\theta, P)$,

$$
\Theta_0(P) = \operatorname{arg\,min}_{\theta \in \Theta} Q(\theta, P)
$$

).

- Consider the family of null hypotheses $H_\theta : \theta \in \Theta_0(P)$, $\theta \in \Theta$. For a procedure that accepts or rejects each $H_\theta$, the *familywise error rate* is

    $$
    \mathrm{FWER}_P = P\{\text{some } H_\theta \text{ with } \theta \in \Theta_0(P) \text{ is rejected}\}.
    $$

    A random set $C_n \subseteq \Theta$ and the procedure that accepts $H_\theta$ exactly when $\theta \in C_n$ determine each other.

- Let $a_n \hat Q_n(\theta)$, $\theta \in \Theta$, be test statistics, large values of which are evidence against $H_\theta$, and for each $K \subseteq \Theta$ let $\hat c_n(K, 1 - \alpha)$ be a critical value for $\sup_{\theta \in K} a_n \hat Q_n(\theta)$. The critical values are *monotone* if $\hat c_n(K, 1 - \alpha) \ge \hat c_n(\Theta_0(P), 1 - \alpha)$ for every $K \supseteq \Theta_0(P)$.
- The *step-down procedure* sets $S_1 = \Theta$ and, for $j = 1, 2, \dots$: if

    $$
    \sup_{\theta \in S_j} a_n \hat Q_n(\theta) \le \hat c_n(S_j, 1 - \alpha),
    $$

    it accepts every $H_\theta$ with $\theta \in S_j$ and stops; otherwise it sets

    $$
    S_{j+1} = \{\theta \in \Theta : a_n \hat Q_n(\theta) \le \hat c_n(S_j, 1 - \alpha)\}
    $$

    and continues. The set of accepted $\theta$ is the step-down confidence region $C_n$.

## Depends on

None: the definition uses only standard probability and linear-algebra notation (random variables, conditional distributions and expectations, Euclidean vectors).

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- J. P. Romano and A. M. Shaikh, "Inference for the identified set in partially identified econometric models", *Econometrica* 78(1):169–211, 2010, <https://doi.org/10.3982/ECTA6706>: Section 1, equation (1); Section 2.1.1 with equations (7)–(8); Section 2.1.2 (test statistics and critical values); Section 2.1.3 with equation (12) and Algorithm 2.1.
