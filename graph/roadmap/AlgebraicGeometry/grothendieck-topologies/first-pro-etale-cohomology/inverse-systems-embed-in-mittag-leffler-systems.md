# Every inverse system of abelian groups is a subsystem of a Mittag-Leffler system

Let $(A_n)_{n \ge 1}$ be an inverse system of abelian groups, with transition maps
$f_{n+1} \colon A_{n+1} \to A_n$. Let $(B_n)_{n \ge 1}$ be the inverse system with
$B_n = A_n \oplus A_{n-1} \oplus \dots \oplus A_1$, and $(C_n)_{n \ge 1}$ the inverse system with
$C_n = A_{n-1} \oplus \dots \oplus A_1$ for $n > 1$ and $C_1 = 0$, both with the projections as
transition maps. Then:

1. the maps $A_n \to B_n$,
   $x \mapsto (x, f_n(x), f_{n-1}(f_n(x)), \dots, f_2(f_3(\cdots f_n(x))))$, form an injective map
   of inverse systems $(A_n) \to (B_n)$;
2. the maps $B_n \to C_n$, $(x_i)_{1 \le i \le n} \mapsto (x_i - f_{i+1}(x_{i+1}))_{1 \le i \le n-1}$,
   form a map of inverse systems, and
   $0 \to (A_n) \to (B_n) \to (C_n) \to 0$ is a short exact sequence of inverse systems;
3. the transition maps of $(B_n)$ and of $(C_n)$ are surjective, so both systems are
   [Mittag-Leffler](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/is-mittag-leffler.md).

In particular every inverse system of abelian groups is a subobject of a Mittag-Leffler system.

This is the construction in the Stacks Project's proof of Lemma 15.88.1: "Let $(B_n)$ be the inverse
system with $B_n = A_n \oplus A_{n-1} \oplus \ldots \oplus A_1$ and transition maps given by
projections. Let $A_n \to B_n$ be given by
$(1, f_n, f_{n-1} \circ f_n, \ldots, f_2 \circ \ldots \circ f_n)$ where $f_i : A_i \to A_{i-1}$ are
the transition maps. In this way we see that every inverse system is a subobject of a ML system", and
"Set $C_n = A_{n-1} \oplus \ldots \oplus A_1$ for $n > 1$ and $C_1 = 0$ with transition maps given by
projections as well. Then there is a short exact sequence of inverse systems
$0 \to (A_n) \to (B_n) \to (C_n) \to 0$ where $B_n \to C_n$ is given by
$(x_i) \mapsto (x_i - f_{i+1}(x_{i+1}))$. Since $(C_n)$ is ML as well".

## Depends on

- [Is Mittag Leffler](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/is-mittag-leffler.md),
  for the Mittag-Leffler condition

## Sources

- The Stacks Project, Tag 07KW (Lemma 15.88.1), its proof,
  <https://stacks.math.columbia.edu/tag/07KW>.
