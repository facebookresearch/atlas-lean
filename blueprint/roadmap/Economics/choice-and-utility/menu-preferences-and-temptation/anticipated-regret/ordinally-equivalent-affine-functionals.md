# Ordinally equivalent affine functionals are positive affine transforms

Let $X$ be a nonempty convex subset of a real vector space, and let $u_1, u_2 : X \to \mathbb R$ be affine: $u_k(\lambda x + (1-\lambda) y) = \lambda u_k(x) + (1-\lambda) u_k(y)$ for $x, y \in X$ and $\lambda \in [0,1]$.

**Lemma.** There are $\alpha \ge 0$ and $\beta \in \mathbb R$ with $u_2 = \alpha u_1 + \beta$ if and only if $u_1(x) \ge u_1(y)$ implies $u_2(x) \ge u_2(y)$ for all $x, y \in X$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

None beyond the statement prerequisites. The proof is the page's own.

- "Only if" is immediate, since $\alpha \ge 0$.
- For "if": if $u_1$ is constant, the hypothesis gives $u_2(x) \ge u_2(y)$ for all $x, y$, so $u_2$ is constant, and $\alpha = 0$ works.
- Otherwise fix $a, b$ with $u_1(a) > u_1(b)$. The hypothesis, applied both ways, makes $u_1(x) = u_1(y)$ imply $u_2(x) = u_2(y)$.
- For $x$ with $u_1(b) \le u_1(x) \le u_1(a)$, affinity gives $\lambda \in [0,1]$ with $u_1(x) = u_1(\lambda a + (1-\lambda) b)$. Hence $u_2(x) = \lambda u_2(a) + (1-\lambda) u_2(b) = \alpha u_1(x) + \beta$, with $\alpha = \frac{u_2(a) - u_2(b)}{u_1(a) - u_1(b)} \ge 0$ and $\beta = u_2(b) - \alpha u_1(b)$.
- If $u_1(x) > u_1(a)$, the same argument for the pair $(x, b)$ gives an affine relation on the larger range. It agrees with $(\alpha, \beta)$ at $a$ and $b$, where $u_1$ takes two values, so it has the same coefficients. The case $u_1(x) < u_1(b)$ is symmetric.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix C.1, Lemma 14 (p. 295). The source cites Ghirardato, Maccheroni and Marinacci (2004), Corollary B.3, for the proof. The proof above is the page's own.
