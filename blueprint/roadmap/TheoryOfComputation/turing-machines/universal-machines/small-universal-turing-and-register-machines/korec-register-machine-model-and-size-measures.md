# Korec's register machine model and program-size measures

In Korec's framework for small universal register machines, a deterministic register machine has $m$ natural-number registers and $s$ non-halting instructions drawn from increment and conditional decrement-and-jump (plus one halt label $h$), measured by the size pair $(m, s)$.

**Definition (Shepherdson–Sturgis; Korec).** A *Minsky–Korec register machine* is a finite program $M = (m, B, i_0, h, P)$ consisting of:

- $m \ge 1$ nonnegative integer registers $R_0, R_1, \dots, R_{m-1} \in \mathbb{N}$;
- a finite set of instruction labels $B$ of cardinality $|B| = s + 1$, with distinguished start label $i_0 \in B$ and halt label $h \in B$;
- a map $P$ assigning to each non-halting label $j \in B \setminus \{h\}$ (of which there are $s$) one deterministic instruction of the form:
  - *Increment:* $j : (\mathrm{ADD}(r), k)$: increment $R_r \leftarrow R_r + 1$ and jump to label $k \in B$;
  - *Conditional decrement:* $j : (\mathrm{SUB}(r), k, \ell)$: if $R_r > 0$, decrement $R_r \leftarrow R_r - 1$ and jump to $k \in B$; if $R_r = 0$, leave $R_r = 0$ and jump to $\ell \in B$;
  while the halt label $h$ carries the sole halting instruction $h : \mathrm{HALT}$.

The *size* of $M$ is measured by its register count $m$ and its non-halting instruction count $s = |B \setminus \{h\}|$ (so $|B| = s + 1$ including $h : \mathrm{HALT}$). Following Korec's I/O convention (inputs placed in $R_1, R_2$ with remaining registers zero, output read from $R_0$ upon reaching $h$):

- $U$ is *strongly universal* for unary partial computable functions if there exist an effective numbering $\phi_e$ of all unary partial computable functions and a computable program code $g(e)$ such that $U$ started on $(R_0, R_1, R_2, \dots) = (0, g(e), x, 0, \dots, 0)$ halts with unencoded output $R_0 = \phi_e(x)$ whenever $\phi_e(x)$ is defined, and diverges otherwise;
- $U$ is *weakly universal* if input $x$ or output $\phi_e(x)$ uses a fixed nontrivial computable encoding (such as a linear/exponential coding) rather than unencoded unary values in $R_2$ and $R_0$.

## Depends on

- [One step of a counter machine](../../../equivalence-of-models/counter-machines/counter-step.md)
- [Every partial recursive function is URM-computable](../../../equivalence-of-models/partrec-to-urm.md)

## Proof depends on

- [Every partial recursive function is URM-computable](../../../equivalence-of-models/partrec-to-urm.md)

## Sources

- I. Korec, "Small universal register machines", *Theoretical Computer Science* 168(2):267–301, 1996, [doi:10.1016/S0304-3975(96)00080-1](https://doi.org/10.1016/S0304-3975(96)00080-1) (Section 2: register machine model, strong vs. weak universality, I/O register conventions, and register/instruction size measures).
- J. C. Shepherdson and H. E. Sturgis, "Computability of recursive functions", *Journal of the ACM* 10(2):217–255, 1963, [doi:10.1145/321160.321170](https://doi.org/10.1145/321160.321170) (Section 2: unlimited register machines).
