# No stable matching rule is obviously strategy-proof for some cyclical priority profiles

Let a two-sided matching market have three men $a, b, c$ and three women $x, y, z$ who find $a, b, c$ acceptable and rank them

$$x:\ a \succ b \succ c, \qquad y:\ b \succ c \succ a, \qquad z:\ c \succ a \succ b,$$

whatever their ranking of other men. Let the women's profile $\bar q$ be fixed. Then no $\bar q$-stable matching rule is OSP-implementable, in the sense of [extensive-form matching mechanisms](extensive-form-matching-mechanisms-and-obvious-strategy-proofness.md). In particular this holds for some $\bar q$ whenever $|M| \ge 3$ and $|W| \ge 3$.

## Depends on

- [Extensive-form matching mechanisms and obvious strategy-proofness](extensive-form-matching-mechanisms-and-obvious-strategy-proofness.md)

## Proof depends on

- [An obviously strategy-proof mechanism implements a strategy-proof rule](an-obviously-strategy-proof-mechanism-implements-a-strategy-proof-rule.md)
- [A stable rule that is strategy-proof for men is men-optimal](a-stable-rule-that-is-strategy-proof-for-men-is-men-optimal.md)

Suppose an OSP mechanism $I$ implements a $\bar q$-stable rule $C$. By the two pages above, $C$ is strategy-proof and therefore picks the men-optimal stable matching at every profile.

*Restricted profiles.* Give every man other than $a, b, c$ the empty list, and give $a, b, c$ lists from

$$P_a = \{zyx,\ yxz\}, \qquad P_b = \{xzy,\ zyx\}, \qquad P_c = \{yxz,\ xzy\},$$

where $zyx$ means $z \succ y \succ x$ with no other woman acceptable; call the two lists of each man his first and second. At these profiles, nobody but $a, b, c$ and $x, y, z$ can be in a blocking pair or a match. So the stable matchings are those of the market of these six agents, with everybody else single.

*Two profiles for $a$.*

- At $\bar p$, where $a, b, c$ take their second, second and first lists, both stable matchings pair $a$ with $x$.
- At $\bar p'$, where they take their first, first and second lists, the stable matchings are $\{a y, b x, c z\}$ and $\{a x, b y, c z\}$. The men-optimal one gives $a$ the woman $y$.
- Under $a$'s list at $\bar p$, $y \succ x$.

The relabeling $a \to b \to c \to a$, $x \to y \to z \to x$ maps $\bar q$ and the sets $P_a, P_b, P_c$ to themselves. So the same holds for $b$ and for $c$.

*The first split.* All restricted profiles start at the root. As $C_a(\bar p) \ne C_a(\bar p')$, they do not all reach the same leaf. Let $n$ be the first node at which two of them take different edges, so all of them pass through $n$.

- At $n$, only the list of $Q(n)$ matters, so $Q(n)$ is one of $a, b, c$, say $m$, and his two lists diverge at $n$.
- The two profiles for $m$ above pass through $n$, with $m$'s lists diverging there. For $m = a$: truthfully, with his list at $\bar p$ (his second list), $a$ gets $x$, below the $y$ he gets by deviating to his first list at $\bar p'$. For $b$ and $c$ the relabeled profiles give the same comparison.
- This violates obvious strategy-proofness at $n$.

For $|M|, |W| \ge 3$, choose three men and three women and let these women rank the three men as above.

## Sources

- Itai Ashlagi and Yannai A. Gonczarowski, "Stable matching mechanisms are not obviously strategy-proof", Journal of Economic Theory (2018), as numbered in the authors' arXiv version (v5), Section 4, Lemma 1, Theorem 3 and their proofs. <https://doi.org/10.1016/j.jet.2018.07.001>
