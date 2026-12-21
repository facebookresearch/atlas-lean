# Unique positive steady state of the two-delay glucose–insulin model

In the two-delay glucose–insulin model, if insulin-dependent glucose utilization can become large enough, the model has exactly one steady state with positive glucose and insulin concentrations.

**Setting.** Consider the [two-delay glucose–insulin model](two-delay-glucose-insulin-model.md), with the constants $G_{in}$, $d_i$, $m_4$, $M_2$, $M_5$ and the functions $f_1,\dots,f_5$ as stated there, and let

$$H(x)=G_{in}-f_2(x)-f_3(x)\,f_4\bigl(f_1(x)/d_i\bigr)+f_5\bigl(f_1(x)/d_i\bigr),\qquad x\ge0 .$$

**Statement.** Interpret the following monotone limit in $[0,+\infty]$. If

$$\lim_{x\to\infty}f_3(x)>\frac{G_{in}-M_2+M_5}{m_4},$$

then the model has a unique positive steady state $(G^*,I^*)$: $G^*$ is the unique root of $H$ in $[0,\infty)$, and $I^*=f_1(G^*)/d_i$.

## Context

This is the first part of the source's Proposition 3.2(i). The source reads the condition as insulin helping the cells to metabolize enough glucose, and it assumes the condition throughout its later analysis, including its [delay-independent stability result](delay-independent-stability-of-the-two-delay-model.md) for this steady state. The proposition's second part, on the existence, positivity and boundedness of solutions, is recorded on the model's page as a remark from the source.

## Depends on

- [Two-delay glucose–insulin model](two-delay-glucose-insulin-model.md)

## Proof depends on

- [Two-delay glucose–insulin model](two-delay-glucose-insulin-model.md)
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), applied to $-H$ on a finite interval for existence of a root

## Expansion

The argument is the source's. A steady state satisfies $I=f_1(G)/d_i$ and $H(G)=0$. The derivative and sign hypotheses on $f_1,\dots,f_5$ give $H'(x)<0$ for $x>0$. Since $f_2(0)=f_3(0)=0$, $H(0)=G_{in}+f_5(f_1(0)/d_i)>0$. As $x\to\infty$, the source bounds the limit of $H$ by $G_{in}-M_2-m_4\lim_{x\to\infty}f_3(x)+M_5$, which is negative under the condition. With the continuity of the $f_j$ on $[0,\infty)$ taken on the model's page, $H$ is continuous and strictly decreasing on $[0,\infty)$. Choose $X>0$ with $H(X)<0$ and apply the intermediate value theorem to $-H$ on $[0,X]$ to obtain a root. Strict decrease makes the root $G^*$ unique in $[0,\infty)$; it is positive because $H(0)>0$, and $I^*=f_1(G^*)/d_i>0$.

## Sources

- J. Li and Y. Kuang, "Analysis of a Model of the Glucose‐Insulin Regulatory System with Two Delays", *SIAM Journal on Applied Mathematics* 67(3) (2007) 757–776, <https://doi.org/10.1137/050634001>; published version, author-hosted copy at <https://math.la.asu.edu/~kuang/paper/twodelay.pdf>: Section 3, Proposition 3.2(i), its first part, and the remark after it, and the standing assumption of condition (i); Appendix A, the proof of the first part of Proposition 3.2(i), with the function in (A.1).
