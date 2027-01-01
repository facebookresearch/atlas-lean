# Milgrom-Roberts LeChatelier principle

With complementary choice variables, the long-run response of a variable to a favorable parameter change weakly exceeds its short-run response with the other variable held fixed. Supermodularity replaces the smoothness and concavity of Samuelson's original principle.

**Setting.** Let $X,Y\subseteq\mathbb{R}$ be nonempty and compact, $T\subseteq\mathbb{R}$, and $f:X\times Y\times T\to\mathbb{R}$ continuous in $(x,y)$, with increasing differences in each pair of $(x,y,t)$. Let $(x^L(t),y^L(t))$ be the greatest maximizer of $f(\cdot,\cdot,t)$ on $X\times Y$. Fix $t_0$ and let $x^S(t)$ be the greatest maximizer of $f(\cdot,y^L(t_0),t)$ on $X$.

**Theorem (Milgrom and Roberts 1996).** For $t\ge t_0$,

$$
x^L(t)\ge x^S(t)\ge x^L(t_0),
$$

and for $t\le t_0$ the reverse inequalities hold.

**Proof idea.** Topkis's theorem makes greatest maximizers nondecreasing, so $y^L(t)\ge y^L(t_0)$. Increasing differences in $(x,y)$ give $x^S(t)\le$ the greatest maximizer of $f(\cdot,y^L(t),t)$, which equals $x^L(t)$. Increasing differences in $(x,t)$ give $x^S(t)\ge x^S(t_0)=x^L(t_0)$.

## Depends on

- [Interval dominance order](interval-dominance-order.md)

## Proof depends on

None.

## Sources

- Milgrom and Roberts (1996), The LeChatelier principle, American Economic Review 86, 173–179; Samuelson (1947), Foundations of Economic Analysis, Harvard University Press.
- [Samuelson (1941), The Stability of Equilibrium: Comparative Statics and Dynamics, Econometrica 9, 97–120 (Samuelson's comparative statics program)](https://doi.org/10.2307/1906872)
- [Related record: a separate 1996 paper by Milgrom and Roberts, Coalition-Proofness and Correlation with Arbitrary Communication Possibilities, Games and Economic Behavior 17, 113–128 (not the LeChatelier paper)](https://doi.org/10.1006/game.1996.0096)
