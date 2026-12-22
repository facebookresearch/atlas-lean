# Normal inhabitants of register state types

Let $P$ be a register program with $m$ registers and halt position $n+1$. Take any position $1\le k\le n+1$ and contents $\vec a\in\mathbb N^m$. Suppose the λP judgement

$$
\Gamma_P\vdash M:P_k\,\bar{\vec a}
$$

holds in the program context and $M$ is in $\beta$-normal form.

Then $M$ is a finite chain of applications of instruction variables. More precisely, for some $r\ge 1$ there are terms $M_1,\ldots,M_r$ with $M_1=M$ and

$$
M_q=d_q\,\bar{\vec b_q}\,M_{q+1}\quad(1\le q<r),\qquad
M_r=d_r\,\bar{\vec b_r}.
$$

Each $d_q$ is one of the instruction variables in $\Gamma_P$, and $\bar{\vec b_q}$ denotes the list of numerals for some $\vec b_q\in\mathbb N^m$. The case $r=1$ has just a single instruction variable applied to its numeral arguments.

## Depends on

- [Register programs with conditional decrement](register-programs-with-conditional-decrement.md)
- [The λP context of a register program](register-program-context-in-lambda-p.md)
- [The calculus λP](the-calculus-lambda-p.md)
- [Typing in a pure type system](../../calculus-of-constructions/typing-2.md)
- [One-step β-reduction of pseudo-terms](../../calculus-of-constructions/step-2.md)

## Proof depends on

- [Beta reduction on pure type system pseudo-terms is confluent](../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md), for confluence and injectivity of $\Pi$ under $\beta$-conversion when inverting application typings.

## Sources

- M. Bezem and J. Springintveld, [*A simple proof of the undecidability of inhabitation in λP*](https://doi.org/10.1017/S0956796800001969), *Journal of Functional Programming* 6(5), 1996, p. 760, Claim following Theorem 4 and the matching of successive premises and conclusions in its proof; pp. 758–759, Definition 2 (instruction variables and halt).
- R. Saillard, [*Rewriting Modulo β in the λΠ-Calculus Modulo*](https://arxiv.org/pdf/1507.08055v1), *EPTCS* 185, 2015, Definition 2.11 and Theorem 2.3, pp. 91–92 (product compatibility from confluence), and the application case in the proof of Lemma 6.3, p. 99 (inversion using product compatibility). Here only $\beta$-conversion is used, with no additional rewrite rules.
