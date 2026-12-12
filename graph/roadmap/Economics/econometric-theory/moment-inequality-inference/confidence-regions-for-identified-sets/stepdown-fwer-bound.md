# Coverage of the identified set by the step-down confidence region

In the setting of [the step-down confidence region](stepdown-confidence-region.md):

**Theorem.**

1. For any procedure that accepts or rejects each $H_\theta$, the set $C_n$ of accepted $\theta$ satisfies $P\{\Theta_0(P) \subseteq C_n\} = 1 - \mathrm{FWER}_P$; conversely, for any random set $C_n$, accepting $H_\theta$ exactly when $\theta \in C_n$ gives $\mathrm{FWER}_P = 1 - P\{\Theta_0(P) \subseteq C_n\}$.
2. If the critical values are monotone, the step-down procedure satisfies

    $$
    \mathrm{FWER}_P \le P\Bigl\{ \sup_{\theta \in \Theta_0(P)} a_n \hat Q_n(\theta) > \hat c_n(\Theta_0(P), 1 - \alpha) \Bigr\}.
    $$

3. If moreover

    $$
    \limsup_{n \to \infty} P\{\sup_{\theta \in \Theta_0(P)} a_n \hat Q_n(\theta) > \hat c_n(\Theta_0(P), 1 - \alpha)\} \le \alpha,
    $$

    then $\limsup_{n \to \infty} \mathrm{FWER}_P \le \alpha$, so $\liminf_{n \to \infty} P\{\Theta_0(P) \subseteq C_n\} \ge 1 - \alpha$.

**Proof of part 2.** On the event of a false rejection, let $\hat j$ be the first step at which some $\theta' \in \Theta_0(P)$ is rejected, so $a_n \hat Q_n(\theta') > \hat c_n(S_{\hat j}, 1 - \alpha)$. No element of $\Theta_0(P)$ was removed before step $\hat j$, so $\Theta_0(P) \subseteq S_{\hat j}$ and monotonicity gives

$$
\hat c_n(S_{\hat j}, 1 - \alpha) \ge \hat c_n(\Theta_0(P), 1 - \alpha);
$$

hence

$$
\sup_{\theta \in \Theta_0(P)} a_n \hat Q_n(\theta) > \hat c_n(\Theta_0(P), 1 - \alpha).
$$

Part 1 holds because the event $\{\Theta_0(P) \subseteq C_n\}$ is the event that no $H_\theta$ with $\theta \in \Theta_0(P)$ is rejected, and part 3 combines parts 1 and 2.

## Depends on

- [Familywise error rate and the step-down confidence region for an identified set](stepdown-confidence-region.md)

## Proof depends on

No page prerequisites beyond those under Depends on. Parts 1 and 2 are proved in full on the page from the definitions; part 3 combines them with the hypothesis by taking limits superior.

## Sources

- J. P. Romano and A. M. Shaikh, "Inference for the identified set in partially identified econometric models", *Econometrica* 78(1):169–211, 2010, <https://doi.org/10.3982/ECTA6706>: Section 2.1.1, Lemma 2.1 and its proof; Section 2.1.3, Theorem 2.1 with equations (11)–(13) and its proof.
