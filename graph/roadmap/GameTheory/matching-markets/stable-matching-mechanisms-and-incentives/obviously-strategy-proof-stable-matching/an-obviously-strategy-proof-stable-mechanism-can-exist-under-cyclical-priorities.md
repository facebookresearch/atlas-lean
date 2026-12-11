# An obviously strategy-proof stable mechanism can exist under cyclical priorities

Take men $a, b, c$, women $x, y, z$, complete lists, and the women's priorities

$$x:\ a \succ b \succ c, \qquad y:\ a \succ c \succ b, \qquad z:\ b \succ a \succ c.$$

This profile is cyclical, since $a \succ_y c \succ_y b \succ_z a$, so it is not [acyclical](acyclical-priority-profiles.md). Yet the men-optimal stable matching rule is OSP-implementable, in the sense of [extensive-form matching mechanisms](extensive-form-matching-mechanisms-and-obvious-strategy-proofness.md), by the following mechanism. "The 2×2 mechanism" means the mechanism of [the acyclical case](with-acyclical-priorities-the-men-optimal-stable-matching-is-obviously-strategy-proof.md) run on the two remaining men and women.

1. Ask $a$ whether $x$ is his top. If so, assign $(a, x)$ and run the 2×2 mechanism.
2. Ask $a$ whether $y$ is his top. If so, assign $(a, y)$ and run the 2×2 mechanism. Otherwise $a$'s top is $z$.
3. Ask $b$ whether $z$ is his top. If so, assign $(b, z)$ and run the 2×2 mechanism.
4. Ask $b$ whether $x$ is his top. If so, assign $(b, x)$, $(a, z)$, $(c, y)$. Otherwise $b$'s top is $y$.
5. Ask $c$ whether he prefers $x$ to $y$. If so, assign $(c, x)$, $(b, y)$, $(a, z)$.
6. Otherwise ask $b$ whether he prefers $z$ to $x$, assign him the preferred one, and run the 2×2 mechanism.

## Depends on

- [Extensive-form matching mechanisms and obvious strategy-proofness](extensive-form-matching-mechanisms-and-obvious-strategy-proofness.md)
- [Acyclical priority profiles](acyclical-priority-profiles.md)

## Proof depends on

- [With acyclical priorities the men-optimal stable matching is obviously strategy-proof](with-acyclical-priorities-the-men-optimal-stable-matching-is-obviously-strategy-proof.md)

Write $\mu^*$ for the men-optimal stable matching, computed by men-proposing deferred acceptance (DA).

*Implementation.*

- *Steps 1–3.* The assigned man and woman are each other's first choices, so the pair is in $\mu^*$. The rest of $\mu^*$ is the men-optimal stable matching of the 2×2 market, by the reduction in the acyclical case.
- *Step 4.* Here $a$ proposes to $z$ and $b$ to $x$. Neither is ever rejected: $z$ would reject $a$ only for $b$, and $x$ would reject $b$ only for $a$, and each of these needs the other rejection first. So $c$ ends with $y$, who ranks him above $b$.
- *Step 5.* Here $a$ proposes to $z$, $b$ to $y$, and $c$ to $x$ before $y$ (after $z$, if $z$ is first, which rejects him for $a$). The same circularity shows that $a$, $b$ and $c$ keep $z$, $y$ and $x$.
- *Step 6.* Here $c$ ranks $y$ above $x$ and proposes to $y$ before $x$, perhaps after being rejected by $z$. As $y$ ranks $c$ above $b$, she rejects $b$.
    - Then $b$ proposes to the better of $z$ and $x$ and keeps it: $z$ ranks $b$ first, and $x$ would reject him only for $a$, who keeps $z$.
    - $a$ keeps $z$ unless $b$ takes it. The pair $(b, w_b)$ is in $\mu^*$.
    - Adding $(b, w_b)$ to any stable matching of the remaining 2×2 market gives a stable matching. $b$ prefers only $y$, who holds a man she ranks above $b$. If $w_b = z$, she ranks $b$ first. If $w_b = x$, then $a$ gets $z$, his first choice.
    - So the 2×2 mechanism completes $\mu^*$.

*Obvious strategy-proofness.* At each node, compare the asked man's worst truthful outcome with his best outcome after a different answer.

- *Steps 1–3, answer no.* The woman named ranks the man first. By stability, his truthful partner is at least as good as her, and answering yes gives him exactly her. Answering yes truthfully gives him his first choice.
- *Step 4.* A truthful yes gives $b$ his top $x$. A truthful no means $b$'s top is $y$. Then he gets $y$ at step 5, or his preferred one of $z, x$ at step 6, at least as good as the $x$ that a yes would give.
- *Step 5.* $c$'s outcomes after a no are $x$ or $y$, since $z$ always goes to $a$ or $b$.
    - A truthful yes gives $c$ his preferred one of $x$ and $y$.
    - A truthful no gives him $y$ or $x$, at worst $x$, which is what a yes would give.
- *Step 6.* $b$ gets $z$ or $x$ in every continuation, and the truthful answer gives him the preferred one.
- *Inside a 2×2 mechanism.* The remaining outcomes of each man are the women of that market, and the acyclical case gives obvious strategy-proofness there.

## Sources

- Itai Ashlagi and Yannai A. Gonczarowski, "Stable matching mechanisms are not obviously strategy-proof", Journal of Economic Theory (2018), as numbered in the authors' arXiv version (v5), Section 3, Example 3. <https://doi.org/10.1016/j.jet.2018.07.001>
