# With acyclical priorities the men-optimal stable matching is obviously strategy-proof

In a two-sided matching market with $|M| = |W|$ and complete preference lists on both sides, let the women's profile $\bar q$ be [acyclical](acyclical-priority-profiles.md). Then the men-optimal stable matching rule $C^{\bar q}$ is OSP-implementable, in the sense of [extensive-form matching mechanisms](extensive-form-matching-mechanisms-and-obvious-strategy-proofness.md). In particular this holds whenever $|M| = |W| = 2$, since a cyclical profile needs three men.

## Depends on

- [Extensive-form matching mechanisms and obvious strategy-proofness](extensive-form-matching-mechanisms-and-obvious-strategy-proofness.md)
- [Acyclical priority profiles](acyclical-priority-profiles.md)

## Proof depends on

- [Serial dictatorship obviously implements stable matching when women agree](serial-dictatorship-obviously-implements-stable-matching-when-women-agree.md)

*Top men.* Call a man a *top man* if some woman ranks him first.

- There are at most two top men. Suppose distinct $a, b, c$ are the first choices of $x, y, z$. If $b \succ_x c$, then $a \succ_x b \succ_x c \succ_z a$. Otherwise $a \succ_x c \succ_x b \succ_y a$. Either way $\bar q$ is cyclical.
- If there are two top men $a$ and $b$, every woman ranks them first and second. If a woman $w$ with first choice $a$ ranked some $d \ne b$ second, then $a \succ_w d \succ_w b \succ_y a$ for a woman $y$ with first choice $b$.
- Removing a man and a woman keeps the profile acyclical, complete and balanced.

*Reduction.* Let $m$ and $w$ be such that $w$ is $m$'s first choice among the women present and $m$ is $w$'s first choice. Then $(m, w)$ is in every stable matching, since otherwise it blocks. A matching containing $(m, w)$ is stable exactly when its restriction to the other agents is stable there, since neither $m$ nor $w$ wants to change. So the men-optimal stable matching is $(m, w)$ together with the men-optimal stable matching of the smaller market. The same reduction applies to two pairs $(a, w_a)$ and $(b, w_b)$ that are in every men-optimal stable matching, provided that $a$ and $b$ have their first choices and each of $w_a, w_b$ prefers only a man who has his first choice.

*The mechanism, by induction on $|M|$.* In each step, "the top of $m$" means $m$'s first choice among the women not yet assigned.

- If there is one top man $m$, all women rank him first. Ask $m$ for his top $w$, assign $(m, w)$, and continue on the smaller market.
- Otherwise let the top men be $a$ and $b$.
    - For each woman $w$ who ranks $a$ first, ask $a$ whether $w$ is his top. If yes, assign $(a, w)$ and continue.
    - Then, for each woman $w$ who ranks $b$ first, ask $b$ whether $w$ is his top. If yes, assign $(b, w)$ and continue.
    - Otherwise, the top $w_a$ of $a$ ranks $b$ first and $a$ second, and the top $w_b$ of $b$ ranks $a$ first and $b$ second. Ask each of $a$ and $b$ for his top, assign $(a, w_a)$ and $(b, w_b)$, and continue.

Each question splits the lists consistent with the man's earlier answers, so the edge sets satisfy the partition condition; edges with no consistent list are omitted.

*It implements $C^{\bar q}$.* The first two kinds of assignment pair a man with his top woman who ranks him first, so the reduction applies. In the last case, men-proposing deferred acceptance computes $C^{\bar q}$.

- There, $a$ proposes to $w_a$ and $b$ to $w_b$.
- $w_a$ would reject $a$ only for $b$, who would propose to her only after $w_b$ rejected him. That would require $a$ to propose to $w_b$, after being rejected by $w_a$.
- So neither is ever rejected, and $(a, w_a), (b, w_b)$ belong to $C^{\bar q}$.
- Then $a$ and $b$ have their tops, $w_a$ prefers only $b$, and $w_b$ prefers only $a$, so the reduction applies.

*Obvious strategy-proofness.* Consider a node where a man $m$ is asked.

- *Asked for his top.* Answering truthfully gives him his top among the remaining women, and every deviation gives him another remaining woman.
- *Asked whether $w$ is his top, and it is.* Truthfully he gets $w$, his best possible outcome from here.
- *Asked whether $w$ is his top, and it is not.* Here $w$ ranks $m$ first. Under truthful play the mechanism ends at $C^{\bar q}$ for $m$'s true list, and in any stable matching $m$ weakly prefers his partner to $w$: otherwise $(m, w)$ would block. The deviation "yes" gives him $w$, and a deviation later at another node is covered by the same comparison.
- So in every case the worst truthful outcome is at least the best deviating outcome.

## Sources

- Itai Ashlagi and Yannai A. Gonczarowski, "Stable matching mechanisms are not obviously strategy-proof", Journal of Economic Theory (2018), as numbered in the authors' arXiv version (v5), Section 3, Example 2 and Theorem 2 with its proof. <https://doi.org/10.1016/j.jet.2018.07.001>
