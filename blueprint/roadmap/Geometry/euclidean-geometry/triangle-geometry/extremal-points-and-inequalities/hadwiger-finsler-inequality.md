# Hadwiger–Finsler inequality

Let $A$, $B$, $C$ be affinely independent points of a real Euclidean affine space, of any dimension, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let $\Delta$ be the area of the triangle and $Q = (a - b)^2 + (b - c)^2 + (c - a)^2$. Then

$$
a^2 + b^2 + c^2 \ge Q + 4 \sqrt{3} \, \Delta,
$$

equivalently $2(ab + bc + ca) - (a^2 + b^2 + c^2) \ge 4 \sqrt{3} \, \Delta$, and equality holds in the first inequality if and only if $a = b = c$.

## Remarks

The sources state the inequality, with equality exactly for the equilateral triangle, for a triangle in the Euclidean plane (Marinescu, Monea, Opincariu and Stroe, the lower bound in inequality (1), p. 57, and Remark 2, p. 61); three affinely independent points of any real Euclidean affine space span such a plane.

## Proof sketch

The Wikipedia article's proof writes $a^2 = (b - c)^2 + 4\Delta \tan(\alpha/2)$, with $\alpha$, $\beta$, $\gamma$ the angles at $A$, $B$, $C$, from the law of cosines and the area formula $\Delta = \tfrac12 bc \sin \alpha$, Mathlib results listed in the [triangle geometry reading guide](../reading-guide.md), sums over the three sides, and bounds $\tan(\alpha/2) + \tan(\beta/2) + \tan(\gamma/2) \ge \sqrt{3}$ by convexity of $\tan$ on $[0, \pi/2)$ and the angle sum.

## Sources

- D. Ş. Marinescu, M. Monea, M. Opincariu and M. Stroe, Note on Hadwiger–Finsler's inequalities, *Journal of Mathematical Inequalities* 6 (2012), no. 1, 57–64, inequality (1), §3 and Remark 2 (p. 61), https://files.ele-math.com/articles/jmi-06-05.pdf.
- Wikipedia, *Hadwiger–Finsler inequality*, revision 1373522519, https://en.wikipedia.org/w/index.php?title=Hadwiger%E2%80%93Finsler_inequality&oldid=1373522519.
