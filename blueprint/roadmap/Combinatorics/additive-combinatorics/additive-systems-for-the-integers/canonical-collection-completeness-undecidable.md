# Completeness of Fractran-type canonical collections is undecidable

No algorithm decides, given a Fractran program, whether the canonical collection built from it is an additive system for the integers; completeness of that collection is equivalent to the program halting on every input.

Let $F=(F_1,\dots,F_m)$, $m\ge1$, be a Fractran program, a nonempty finite list of positive rationals. Its inputs are the nonnegative integers. On input $0$ the program halts immediately, before any fraction is tried. On a positive input $n$ one Fractran step replaces $n$ by $nF_j$ for the first $j$ such that $nF_j$ is an integer; the program halts on $n$ when no such $j$ exists, and it halts on an input when its trajectory of steps reaches such a number or $0$. Let $f_F:\mathbb N_0\to\mathbb N_0$ be given by $f_F(0)=0$, by $f_F(n)=nF_j$ when a step applies to $n>0$, and by $f_F(n)=0$ when the program halts on $n>0$ without a step; so $0$ is absorbing, and $f_F(n)=0$ marks halting, since a step from a positive integer gives a positive integer. Set $b=1+\lceil\max_jF_j\rceil$ and $b_i=b^{i+1}$. The *Fractran-type* [canonical collection](canonical-collections-for-the-integers.md) $\mathcal A_F$ has bases $(b_i)$ and the canonical system with $f_i(r)=f_F(r)$ for $0\le r<b_i-1$ and $f_i(b_i-1)=1$; it is determined by the finite data $F$.

**Theorem (Zabolotskii).**
1. A Fractran program $F$ halts on every input iff $\mathcal A_F$ is complete, that is, an [additive system](additive-systems-for-a-commutative-monoid.md) for $\mathbb Z$.
2. Consequently it is undecidable, given a Fractran program $F$, whether $\mathcal A_F$ is complete.

The source also gives a canonical collection whose completeness is equivalent to the Collatz conjecture (Theorem 1). For additive systems for $\mathbb N_0$, in contrast, de Bruijn's theorem describes all of them as contractions of mixed-radix number systems.

## Depends on

- [Fractran programs and their ordered step function](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/generalized-collatz-problem/fractran-programs.md)
- [Canonical collections for the integers](canonical-collections-for-the-integers.md)
- [Additive systems for a commutative monoid](additive-systems-for-a-commutative-monoid.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Completeness of the collection is equivalent to completeness of its indexed places](is-additive-system-collection-iff.md)
- [Completeness of the indexed places is equivalent to every integer trajectory reaching zero](is-additive-system-iff.md)
- [Uniform halting of Fractran programs is $\Pi^0_2$-complete](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/generalized-collatz-problem/uniform-halting-of-fractran-programs-is-pi02.md)

## Expansion

For part 1, the trajectory criterion reduces completeness to every integer's trajectory reaching $0$. The Fractran-specific step is to compare these trajectories in both directions. In the forward simulation, a value $0\le n_i<b_i-1$ follows $f_F$, while the exceptional value $b_i-1$ is sent to $1$. The comparison must account for entry into the simulation range from arbitrary integer starts, including negative ones. In the converse direction, for each positive Fractran input $n$, the canonical trajectory starting at $n\,b^{L(L+1)/2}$ with $L=\lceil\log_b(n+1)\rceil$ reaches $n$ after $L$ steps. It is this trajectory comparison, not the general uniform-halting theorem, that an expansion of part 1 must supply.

For part 2, suppose there were a completeness decider. To decide uniform halting on positive starting values, answer yes if the input program is empty: no fraction can apply. Otherwise the program $F$ is nonempty, so form $\mathcal A_F$ and use the decider. By part 1 its answer is yes exactly when $F$ halts on every positive start, since $0$ already halts by convention in the construction. This would decide the $\Pi^0_2$-complete uniform halting problem.

## Sources

- Andrei Zabolotskii, "Additive systems for $\mathbb Z$ are undecidable", *Journal of Combinatorial Mathematics and Combinatorial Computing* 130:241–253, 2026, doi:[10.61091/jcmcc130-16](https://doi.org/10.61091/jcmcc130-16); read in arXiv:2508.17285v2, whose numbering is used here: Definition 6, Theorem 2 and its proof, Corollary 2, Section 2 (de Bruijn's theorem) and Theorem 1.
- J. Endrullis, C. Grabmayer and D. Hendriks, "Complexity of Fractran and productivity", in *Automated Deduction – CADE-22*, Springer, 2009, pp. 371–387, doi:10.1007/978-3-642-02959-2_28; Definition 2.1 and Theorem 2.2 in [arXiv:0903.4366v3](https://arxiv.org/abs/0903.4366v3).
