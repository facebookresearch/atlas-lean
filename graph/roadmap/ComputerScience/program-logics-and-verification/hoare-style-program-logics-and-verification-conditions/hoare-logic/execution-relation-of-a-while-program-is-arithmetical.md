# The execution relation of a while program is arithmetical

The relation between the initial and the final values of the variables of a while program over integer arithmetic, in its terminating executions, is definable by a formula of first-order arithmetic.

**Setting.** Let $\mathcal N$ be the [language of first-order arithmetic interpreted in $\mathbb Z$](first-order-arithmetic-as-an-assertion-language.md), and let $C$ be a quantifier-free while program over $\mathcal N$, that is, one whose assigned expressions are terms and whose guards are quantifier-free formulas of $\mathcal N$. Its executions $\langle C,s\rangle\Downarrow t$ between stores with values in $\mathbb Z$ are those of [executions of while programs over a structure](executions-of-while-programs-over-a-structure.md). Let $x_1,\dots,x_n$ be distinct variables that include every variable occurring in $C$.

**Theorem.** There is a formula $\tau_C$ of $\mathcal N$ whose free variables are among $2n$ distinct variables $u_1,\dots,u_n,v_1,\dots,v_n$ such that, for all $d,e\in\mathbb Z^n$, $\tau_C$ holds with $u_j=d_j$ and $v_j=e_j$ if and only if there are stores $s$ and $t$ with $\langle C,s\rangle\Downarrow t$, $s(x_j)=d_j$ and $t(x_j)=e_j$ for every $j$.

## Depends on

- [First-order arithmetic as an assertion language](first-order-arithmetic-as-an-assertion-language.md)
- [Executions of while programs over a first-order structure](executions-of-while-programs-over-a-structure.md)

## Proof depends on

- [Executions depend only on the variables that occur](executions-depend-only-on-occurring-variables.md)
- [The reflexive transitive closure of an arithmetical relation is arithmetical](reflexive-transitive-closure-of-an-arithmetical-relation.md)

## Sources

- S. A. Cook, "Soundness and completeness of an axiom system for program verification", *SIAM Journal on Computing* 7(1):70–90, 1978, <http://www.cs.utoronto.ca/~sacook/homepage/soundness.pdf>: Section 6, proof of Lemma 5, which obtains the definability from the fact that a program computes a partial recursive function and that partial recursive functions are expressible in $\mathcal N$.
