# Derivative of a Picard iterate on a closed interval

Let $E$ be a real Banach space, $B\subseteq E$, and $I=[a,b]$ for real $a\le b$. Suppose $f:\mathbb R\times E\to E$ is continuous on $I\times B$ and $x:\mathbb R\to E$ is continuous on $I$ with $x(I)\subseteq B$.

For $t_0\in I$ and any $z\in E$, define the Picard iterate $P:\mathbb R\to E$ using the [oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) for Lebesgue measure:

$$
P(u)=z+\int_{t_0}^u f(s,x(s))\,ds.
$$

At every $t\in I$, $P$ has derivative $f(t,x(t))$ within $I$. For $a<b$ this means the right derivative at $a$, the left derivative at $b$ and the ordinary derivative in the interior. For $a=b$ the derivative condition within $I$ is vacuous.

## Sources

- Mathlib, [`ODE.hasDerivWithinAt_picard_Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/PicardLindelof.lean#L484-L490).
