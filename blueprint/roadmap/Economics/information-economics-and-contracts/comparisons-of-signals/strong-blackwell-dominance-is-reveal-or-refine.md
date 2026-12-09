# Strong Blackwell dominance is reveal-or-refine

Let $\Omega$ be a nonempty finite state space, and fix a full-support prior $\mu$ with $\mu(\omega)>0$ for every state and $\sum_\omega\mu(\omega)=1$. Conditional on each state, use uniform Lebesgue probability on $[0,1]$. Signals have null-measurable state sections. For events $c\subseteq\Omega\times[0,1]$ with null-measurable state sections, write $p(c\mid\omega)=\lambda\{x:(\omega,x)\in c\}$ and $\Pr(c)=\sum_\omega\mu(\omega)p(c\mid\omega)$.

Represent a decision problem $D$ by a nonempty compact set $A\subseteq\mathbb R^\Omega$ of payoff vectors, with utility $u(a,\omega)=a(\omega)$. Its signal value is
$$
v_D(\pi)=\sum_{s\in\pi}\max_{a\in A}\sum_\omega\mu(\omega)p(s\mid\omega)a(\omega),
$$
where the maximum is represented by the real supremum and null realizations contribute zero. Write $\pi\,V_{\mathbb D}\,\pi'$ when $v_D(\pi)\ge v_D(\pi')$ for every $D\in\mathbb D$, and let $B$ be this value dominance relation over all decision problems. A class $\mathbb D$ is discriminating if every pair of distinct states has a problem in the class with disjoint sets of optimal actions. Equalities of signals are literal.

In [signals and their comparisons](signals-as-partitions-and-strengthened-comparisons.md), say that $\pi$ *reveals-or-refines* $\pi'$, written $\pi\, O\, \pi'$, if every realization $s \in \pi$ of positive probability either reveals the state ($p(s \mid \omega) > 0$ for at most one $\omega$) or is contained in some $s' \in \pi'$ up to a null set ($\Pr(s \setminus s') = 0$). Then for every discriminating class $\mathbb D$:

1. $\pi\, \overline{V_{\mathbb D}}\, \pi'$ if and only if $\pi\, O\, \pi'$; in particular $\overline B = O$;
2. if $\pi$ does not reveal-or-refine $\pi'$, there is a signal $\hat\pi$ with $\pi \vee \hat\pi = \hat\pi$ such that $\pi' \vee \hat\pi$ has strictly higher value than $\hat\pi$ in some $D \in \mathbb D$ and at least its value in every decision problem.

## Expansion

Statement prerequisites:

- [Signals as partitions and strengthened comparisons](signals-as-partitions-and-strengthened-comparisons.md)

Proof prerequisites:

None: the argument is self-contained.

## Sources

- B. Brooks, A. Frankel and E. Kamenica, "Comparisons of signals", *American Economic Review* 114(9) (2024), 2981–3006, <https://doi.org/10.1257/aer.20230430>: Section II.B (p. 2987: the reveal-or-refine relation and Theorem 1, with the strengthening of the converse stated after its proof on p. 2988) and Section IV (p. 2994: Theorem 1′ with its proof), with proofs that this page follows. This page reads the containment of a realization in a realization of $\pi'$ up to a null set, so that the relation does not depend on null sets.
