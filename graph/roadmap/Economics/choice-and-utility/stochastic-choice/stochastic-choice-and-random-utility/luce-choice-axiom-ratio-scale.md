# Luce choice axiom and the ratio-scale representation

Luce's choice axiom says that conditional choice within a submenu does not depend on the rest of the menu; for positive choice probabilities it is equivalent to choosing proportionally to fixed positive weights.

**Setting.** $X$ is finite with $|X|\ge2$ and $\rho$ is a positive random choice rule on all nonempty $A\subseteq X$. The choice axiom holds if, for all $x\in B\subseteq A$,

$$
\rho(x,A)=\rho(x,B)\,\rho(B,A).
$$

**Theorem (Luce 1959).** $\rho$ satisfies the choice axiom if and only if there is $v:X\to(0,\infty)$ with

$$
\rho(x,A)=\frac{v(x)}{\sum_{y\in A}v(y)}\qquad(x\in A),
$$

and $v$ is unique up to multiplication by a positive constant. In that case, for distinct $x,y,z$,

$$
p(x,y)\,p(y,z)\,p(z,x)=p(x,z)\,p(z,y)\,p(y,x),
$$

and the binary probabilities satisfy strong stochastic transitivity.

**Proof sketch.** Put $v(x)=\rho(x,X)>0$. The axiom with $A=X$ gives $\rho(x,B)=v(x)/\rho(B,X)=v(x)/\sum_{y\in B}v(y)$. Conversely the ratio form satisfies the axiom by direct substitution. Uniqueness follows from $v(x)/v(y)=p(x,y)/p(y,x)$. Both sides of the product rule equal $v(x)v(y)v(z)$ divided by the same product of pairwise sums. Finally $p(x,y)\ge\frac12$ iff $v(x)\ge v(y)$, and $t\mapsto t/(t+s)$ is increasing, which yields strong stochastic transitivity.

## Depends on

- [Random choice rule](random-choice-rule.md)
- [Weak, moderate and strong stochastic transitivity](stochastic-transitivity.md)

## Proof depends on

None.

## Sources

- Luce, R. D. (1959), Individual Choice Behavior: A Theoretical Analysis, Wiley. Related record of the preceding technical report: [A theory of individual choice behavior (1957)](https://doi.org/10.21236/ad0130718).
