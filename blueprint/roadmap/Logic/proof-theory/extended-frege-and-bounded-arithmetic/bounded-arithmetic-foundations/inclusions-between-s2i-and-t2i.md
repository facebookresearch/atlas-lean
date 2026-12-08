# Hierarchy inclusions between S^i_2 and T^i_2

Buss's bounded arithmetic fragments form an interleaved ascending chain $S^1_2 \subseteq T^1_2 \subseteq S^2_2 \subseteq T^2_2 \subseteq \dots \subseteq S_2$, where every $T^i_2$ proves $S^i_2$ and every $S^{i+1}_2$ proves $T^i_2$ for $i \ge 1$.

For each integer $i \ge 0$, let $S^i_2 = \mathrm{BASIC} + \Sigma^b_i\text{-}\mathrm{PIND}$ and $T^i_2 = \mathrm{BASIC} + \Sigma^b_i\text{-}\mathrm{IND}$, and let $S_2 = \bigcup_{i \ge 1} S^i_2$ and $T_2 = \bigcup_{i \ge 1} T^i_2$.

**Theorem (Buss).** For every integer $i \ge 1$:

1. $T^i_2 \vdash S^i_2$ (every theorem of $S^i_2$ is provable in $T^i_2$).
2. $S^{i+1}_2 \vdash T^i_2$ (every theorem of $T^i_2$ is provable in $S^{i+1}_2$).
3. Consequently,

$$
S^1_2 \subseteq T^1_2 \subseteq S^2_2 \subseteq T^2_2 \subseteq \cdots \subseteq S_2 = T_2,
$$

and for every $i \ge 1$, each fragment $S^i_2$ and $T^i_2$ is finitely axiomatizable.

**Proof sketch.** For (1), $\Sigma^b_i\text{-}\mathrm{IND}$ directly implies $\Sigma^b_i\text{-}\mathrm{LIND}$ (since $\forall y\,\varphi(y)$ implies $\forall x\,\varphi(|x|)$), which is equivalent to $S^i_2$ for $i \ge 1$. For (2), given $\varphi \in \Sigma^b_i$ satisfying $\varphi(0)$ and $\forall y\,(\varphi(y) \to \varphi(y+1))$, suppose for contradiction that $\neg \varphi(a)$ for some $a > 0$, and apply $\Sigma^b_{i+1}\text{-}\mathrm{LIND}$ (available in $S^{i+1}_2$) to the halving-interval formula $\theta(k) := \exists x \le a\, \exists y \le a\, \bigl(x < y \le x + \lceil a / 2^k \rceil \wedge \varphi(x) \wedge \neg \varphi(y)\bigr)$, which is $\Sigma^b_{i+1}$ since $\varphi \in \Sigma^b_i$. At $k = 0$, $(x, y) = (0, a)$ witnesses $\theta(0)$; if $(x, y)$ witnesses $\theta(k)$ with $y - x > 1$, splitting at the integer midpoint $m = \lfloor (x + y) / 2 \rfloor$ gives $x < m < y$ with both $m - x$ and $y - m$ at most $\lceil (y - x) / 2 \rceil \le \lceil a / 2^{k+1} \rceil$, so either $(m, y)$ (if $\varphi(m)$ holds) or $(x, m)$ (if $\neg \varphi(m)$ holds) witnesses $\theta(k+1)$ (and if $y = x + 1$, $(x, y)$ already witnesses $\theta(k+1)$). Hence $\theta(|a|)$ holds, where $\lceil a / 2^{|a|} \rceil = 1$, forcing $y = x + 1$ with $\varphi(x) \wedge \neg \varphi(x+1)$, contradicting the induction step.

## Depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)
- [Equivalence of PIND and LIND over BASIC](equivalence-of-pind-and-lind.md)

## Proof depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)
- [Equivalence of PIND and LIND over BASIC](equivalence-of-pind-and-lind.md)

## Sources

- S. R. Buss, *Bounded Arithmetic*, Bibliopolis, Naples, 1986, [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/bussbook/](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/bussbook/) (Chapter 2, Theorem 2.7: $S^i_2 \subseteq T^i_2 \subseteq S^{i+1}_2$).
- S. R. Buss, "Bounded arithmetic and propositional proof complexity", in *Logic of Computation* (H. Schwichtenberg, ed.), Springer, 1997, [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf) (Section 2, Theorem 3).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 5.2, Theorem 5.2.6).
