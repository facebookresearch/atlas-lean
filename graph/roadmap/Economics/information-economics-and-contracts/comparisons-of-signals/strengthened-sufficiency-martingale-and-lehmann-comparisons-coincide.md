# Strengthened sufficiency, martingale and Lehmann comparisons coincide

In [signals and their comparisons](signals-as-partitions-and-strengthened-comparisons.md), $\pi$ is *sufficient* for $\pi'$, written $\pi\, S\, \pi'$, if $\pi \vee \pi'$ has the value of $\pi$ in every decision problem; $\pi$ *martingale dominates* $\pi'$, written $\pi\, M\, \pi'$, if $\mathbb{E}[\tilde\mu_\pi \mid \tilde s_{\pi'}] = \tilde\mu_{\pi'}$ for every interior prior, where $\tilde s_{\pi'}$ is the realization of $\pi'$ and $\tilde\mu_\pi$ the posterior after observing $\pi$; and the *belief coarsening* $C(\pi)$ is the finest coarsening of $\pi$ whose distinct realizations induce distinct posteriors. When $\Omega$ is ordered, $L = V_{\mathbb D}$ for Lehmann's class $\mathbb D$ of monotone decision problems. Then:

1. $\pi\, S\, \pi'$ if and only if $\pi \vee \pi' \sim \pi$;
2. $O \subseteq \overline B \subseteq S \subseteq M \subseteq B$;
3. if $\mathcal P$ is a relation on signals with $O \subseteq \mathcal P \subseteq V_{\mathbb D}$ for some discriminating $\mathbb D$, then $\overline{\mathcal P} = O$; in particular $\overline S = \overline M = \overline B = O$, and Lehmann's class is discriminating, so $\overline L = O$;
4. $\pi\, M\, \pi'$ if and only if $C(\pi)\, S\, \pi'$.

## Proof sketch

For 1, if $\pi \vee \pi' \sim \pi$ the values agree; conversely, equal values in every problem give $\pi\, B\, (\pi \vee \pi')$, while $(\pi \vee \pi')\, B\, \pi$ always holds, and mean-preserving spreads in both directions coincide. For 2, $O \subseteq \overline B$ is [reveal-or-refine](strong-blackwell-dominance-is-reveal-or-refine.md); taking $\hat\pi = \pi$ in $\pi\, \overline B\, \pi'$ gives $\pi\, B\, (\pi \vee \pi')$, hence $\pi\, S\, \pi'$ by 1. If $\pi\, S\, \pi'$, then $\pi \vee \pi'$ refines $\pi$ with the same experiment, so its posterior equals that of $\pi$ almost surely, and the law of iterated expectations for the refinement $\pi \vee \pi'$ of $\pi'$ gives $\pi\, M\, \pi'$. If $\pi\, M\, \pi'$, the distribution of $\tilde\mu_\pi$ is a mean-preserving spread of that of $\tilde\mu_{\pi'}$, so $\pi\, B\, \pi'$. For 3, item 1 of reveal-or-refine gives

$$
\overline{V_{\mathbb D}} = O \subseteq \mathcal P \subseteq V_{\mathbb D},
$$

and [the strengthening lemma](signals-as-partitions-and-strengthened-comparisons.md) gives $\overline{\mathcal P} = O$; item 2 places $S$, $M$ and $B$ between $O$ and $B = V_{\mathbb D}$ for the discriminating class of all decision problems. Lehmann's class is discriminating when $\Omega$ is linearly ordered: for states $\omega_1 < \omega_2$, the problem with two actions, paying $1$ on $\{\omega \le \omega_1\}$ and on its complement respectively, is monotone, and its optimal actions at $\omega_1$ and $\omega_2$ differ, so the general clause gives $\overline L = O$. The proof above covers items 1 to 3, using for item 2 that a refinement with the same experiment has almost surely the same posterior.

## Depends on

- [Strong Blackwell dominance is reveal-or-refine](strong-blackwell-dominance-is-reveal-or-refine.md)

## Proof depends on

- [Signals as partitions and strengthened comparisons](signals-as-partitions-and-strengthened-comparisons.md)
- [Strong Blackwell dominance is reveal-or-refine](strong-blackwell-dominance-is-reveal-or-refine.md)

## Sources

- B. Brooks, A. Frankel and E. Kamenica, "Comparisons of signals", *American Economic Review* 114(9) (2024), 2981–3006, <https://doi.org/10.1257/aer.20230430>: Section III.A (p. 2989: sufficiency and Remark 4), Remark 6 (p. 2990), Section III.B (p. 2992: the martingale relation and Remarks 8, 9 and 10, with the proof of Remark 9 in Appendix A.2), Section III.C (p. 2993: Lehmann's class, which the source states is discriminating) and Theorem 2 with Corollary 1 (p. 2995).
