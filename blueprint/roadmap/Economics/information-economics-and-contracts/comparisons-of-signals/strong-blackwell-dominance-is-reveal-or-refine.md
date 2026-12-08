# Strong Blackwell dominance is reveal-or-refine

In [signals and their comparisons](signals-as-partitions-and-strengthened-comparisons.md), say that $\pi$ *reveals-or-refines* $\pi'$, written $\pi\, O\, \pi'$, if every realization $s \in \pi$ of positive probability either reveals the state ($p(s \mid \omega) > 0$ for at most one $\omega$) or is contained in some $s' \in \pi'$ up to a null set ($\Pr(s \setminus s') = 0$). Then for every discriminating class $\mathbb D$:

1. $\pi\, \overline{V_{\mathbb D}}\, \pi'$ if and only if $\pi\, O\, \pi'$; in particular $\overline B = O$;
2. if $\pi$ does not reveal-or-refine $\pi'$, there is a signal $\hat\pi$ with $\pi \vee \hat\pi = \hat\pi$ such that $\pi' \vee \hat\pi$ has strictly higher value than $\hat\pi$ in some $D \in \mathbb D$ and at least its value in every decision problem.

## Proof

*Reveal-or-refine implies strong dominance.* Fix $\hat\pi$ and a decision problem, and write $W(c) = \Pr(c)\max_a \mathbb{E}[u(a, \omega) \mid c]$ for an event $c$, so that the value of a signal is the sum of $W$ over its realizations and splitting an event does not decrease the sum. The value of $\pi' \vee \hat\pi$ is

$$
\sum_{s', \hat s}W(s' \cap \hat s) \le \sum_{s \in \pi}\sum_{s', \hat s}W(s \cap s' \cap \hat s).
$$

Fix $s \in \pi$ of positive probability. If $s$ is contained in $s'_0$ up to a null set, the inner sum is $\sum_{\hat s}W(s \cap \hat s)$; if $s$ reveals the state $\omega_s$, every event inside $s$ of positive probability has posterior $\delta_{\omega_s}$, and the inner sum is $\Pr(s)\max_a u(a, \omega_s) = \sum_{\hat s}W(s \cap \hat s)$. Summing over $s$ gives the value of $\pi \vee \hat\pi$.

*Failure of reveal-or-refine.* Let $s \in \pi$ have positive probability, not reveal the state, and satisfy $\Pr(s \setminus s') > 0$ for every $s' \in \pi'$. Let $W_s$ be the states with $p(s \mid \omega) > 0$, so $|W_s| \ge 2$, and for $\omega \in W_s$ let $S'(\omega)$ be the realizations $s'$ with $\Pr(s \cap s' \cap \{\omega\} \times [0, 1]) > 0$. If all $S'(\omega)$, $\omega \in W_s$, were the same singleton $\{s'_0\}$, then $\Pr(s \setminus s'_0) = 0$; so there are $\omega_1 \ne \omega_2$ in $W_s$ and $s'_1 \ne s'_2$ with $s'_k \in S'(\omega_k)$. Let

$$
E = (s \cap s'_1 \cap \{\omega_1\} \times [0, 1]) \cup (s \cap s'_2 \cap \{\omega_2\} \times [0, 1])
$$

and $\hat\pi = \pi \vee \{E, E^c\}$. Then $\pi \vee \hat\pi = \hat\pi$, and $\pi' \vee \hat\pi$ refines $\hat\pi$, so it has at least its value everywhere; on the realization $E$ of $\hat\pi$, whose posterior puts positive weight on both $\omega_1$ and $\omega_2$, $\pi' \vee \hat\pi$ reveals the state. Take $(A, u) \in \mathbb D$ with disjoint sets of optimal actions at $\omega_1$ and $\omega_2$: by continuity and compactness, no action attains both maxima, so

$$
\max_a \mathbb{E}[u \mid E] < \Pr(\omega_1 \mid E)\max_a u(a, \omega_1) + \Pr(\omega_2 \mid E)\max_a u(a, \omega_2),
$$

and $\pi' \vee \hat\pi$ has strictly higher value than $\pi \vee \hat\pi$. This proves 2 and the converse in 1; the class of all decision problems is discriminating, which gives $\overline B = O$.

## Depends on

- [Signals as partitions and strengthened comparisons](signals-as-partitions-and-strengthened-comparisons.md)

## Proof depends on

None: the argument is self-contained.

## Sources

- B. Brooks, A. Frankel and E. Kamenica, "Comparisons of signals", *American Economic Review* 114(9) (2024), 2981–3006, <https://doi.org/10.1257/aer.20230430>: Section II.B (p. 2987: the reveal-or-refine relation and Theorem 1, with the strengthening of the converse stated after its proof on p. 2988) and Section IV (p. 2994: Theorem 1′ with its proof), with proofs that this page follows. This page reads the containment of a realization in a realization of $\pi'$ up to a null set, so that the relation does not depend on null sets.
