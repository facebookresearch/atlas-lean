# Constructive circuits versus logical correctness

A cyclic Boolean circuit, or a cyclic program translated into such a circuit, can have exactly one consistent behaviour and still be rejected: the constructive semantics accepts only behaviours that can be computed by propagating known values, never by guessing.

A **circuit** $C$ is a system of equations $X = e$, one per variable, where $e$ is built from input names, variables, $\mathtt{not}$ and $\mathtt{or}$ ($x \mathbin{\mathtt{and}} y$ abbreviates $\mathtt{not}(\mathtt{not}\,x \mathbin{\mathtt{or}} \mathtt{not}\,y)$); equations may be cyclic. Fix an input assignment $I$ of $0$ or $1$ to each input.

- $C$ is **logically correct** for $I$ if its equations have exactly one Boolean solution: existence is *reactivity*, uniqueness *determinism*.
- $C$ is **constructive** for $I$ if every variable gets a Boolean value by the rules: an input has its value under $I$; $X$ has value $b$ if its defining expression does; $\mathtt{not}\,e$ has value $\bar b$ if $e$ has value $b$; $e \mathbin{\mathtt{or}} e'$ has value $1$ if $e$ or $e'$ has value $1$, and value $0$ if both have value $0$.

Equivalently, $C$ is constructive for $I$ if each variable rewrites to a constant using the oriented equations and constant folding ($\mathtt{not}\,0 \to 1$, $\mathtt{not}\,1 \to 0$, $1 \mathbin{\mathtt{or}} x \to 1$, $x \mathbin{\mathtt{or}} 1 \to 1$, $0 \mathbin{\mathtt{or}} 0 \to 0$); or if, interpreting variables in the Scott Booleans $\{\bot, 0, 1\}$ ordered by information ($\bot$ below $0$ and below $1$, and $0$, $1$ incomparable), the least fixed point of the monotone map $C_I$ on variable assignments has no $\bot$ component. Here $\mathtt{not}$ and $\mathtt{or}$ are the least monotone functions on $\{\bot, 0, 1\}$ satisfying the constant-folding equations, read for every $x \in \{\bot, 0, 1\}$: $\mathtt{not}\,0 = 1$, $\mathtt{not}\,1 = 0$, $1 \mathbin{\mathtt{or}} x = 1$, $x \mathbin{\mathtt{or}} 1 = 1$ and $0 \mathbin{\mathtt{or}} 0 = 0$. So $\mathtt{not}\,\bot = \bot$, and $\mathtt{or}$ is the parallel or: $1 \mathbin{\mathtt{or}} \bot = \bot \mathbin{\mathtt{or}} 1 = 1$, $0 \mathbin{\mathtt{or}} \bot = \bot \mathbin{\mathtt{or}} 0 = \bot \mathbin{\mathtt{or}} \bot = \bot$. The three formulations agree.

Constructiveness implies logical correctness: the derived values form the unique solution. The converse fails:

- *Hamlet*, $X = X \mathbin{\mathtt{or}} \mathtt{not}\,X$, has the unique solution $X = 1$ by excluded middle, but no derivation, since proving a value of $X \mathbin{\mathtt{or}} \mathtt{not}\,X$ needs a value of $X$ first.
- *Strange*, $X = X$ and $Y = X \mathbin{\mathtt{and}} \mathtt{not}\,Y$, has the unique solution $X = Y = 0$ but is not constructive.

Cycles as such are allowed: *GoodCycle1*, $X = (\mathtt{not}\,I) \mathbin{\mathtt{and}} Y$ and $Y = I \mathbin{\mathtt{and}} X$, is constructive for both values of $I$, each value cutting the cycle.

In Esterel the same notions apply to reactions. With output $X$, $\mathtt{present}\ X\ \mathtt{else}\ \mathtt{emit}\ X$ corresponds to $X = \mathtt{not}\,X$ and is not reactive, while $\mathtt{present}\ X\ \mathtt{then}\ \mathtt{emit}\ X$ corresponds to $X = X$ and is not deterministic; both are rejected. A circuit with registers is constructive if its combinational part is constructive for every input and every reachable state, and constructiveness of combinational and sequential circuits is decidable.

## Depends on

- [The least fixed point lies below every prefixed point](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp-le.md)
- [The least fixed point is a fixed point](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp-eq.md)

## Proof depends on

None.

## Expansion

Derived here; no cited source states it. The parallel $\mathtt{or}$ is the greatest monotone extension of the Boolean $\mathtt{or}$, not the least one, which is the strict or with $1 \mathbin{\mathtt{or}} \bot = \bot$. For example, $X = I \mathbin{\mathtt{or}} X$ with $I = 1$ is constructive under all three formulations: the rule for $\mathtt{or}$ derives $X = 1$ from $I = 1$; the term $1 \mathbin{\mathtt{or}} X$ folds to $1$; and the least fixed point is $X = 1 \mathbin{\mathtt{or}} \bot = 1$. With the strict or the least fixed point would be $X = \bot$, which is why the parallel or is the right reading.

## Sources

- [G. Berry, "The foundations of Esterel", Chapter 14 of G. Plotkin, C. Stirling and M. Tofte (eds.), *Proof, Language, and Interaction: Essays in Honour of Robin Milner*, MIT Press, 2000 (listed on the Esterel main-papers page)](http://www-sop.inria.fr/meije/esterel/doc/main-papers.html): Section 5.2 (reactivity, determinism, the two paradoxical Esterel programs, GoodCycle1 and GoodCycle2), Section 5.3 (logical correctness; Strange), Section 5.4 (circuit translation; the GoodCycle and Strange circuits), Section 5.5 (Hamlet) and Section 5.6 (the proof rules, the constant-folding rules, the Scott-Boolean formulation with the operators as the least monotonic functions satisfying the constant-folding equations and $\mathtt{or}$ as Plotkin's parallel or, the agreement of the three formulations, constructive implies logically correct, sequential circuits, decidability)
- [T. R. Shiple, G. Berry and H. Touati, "Constructive analysis of cyclic circuits", in *Proceedings of the European Design and Test Conference (ED&TC 1996)*, IEEE, 1996, pp. 328–333](https://doi.org/10.1109/EDTC.1996.494321): Section 1.2: unique Boolean solution versus electrical stabilization, the circuit $x = x + \bar{x}$, and the logical, semantical (Scott Booleans, ternary analysis) and electrical characterizations of constructive circuits
- [G. Berry, "The foundations of Esterel", Chapter 14 of G. Plotkin, C. Stirling and M. Tofte (eds.), *Proof, Language, and Interaction: Essays in Honour of Robin Milner*, MIT Press, 2000, author's preprint of the chapter — readable copy](https://misc.lassi.io/2022/foundations-of-esterel.pdf)
- [T. R. Shiple, G. Berry and H. Touati, "Constructive analysis of cyclic circuits", in *Proceedings of the European Design and Test Conference (ED&TC 1996)*, IEEE, 1996, pp. 328–333 — readable copy](https://cecs.uci.edu/~papers/compendium94-03/papers/1996/edt96/pdffiles/07a_1.pdf)
- [T. R. Shiple, *Formal Analysis of Synchronous Circuits*, PhD dissertation, University of California at Berkeley, 1996 (Memorandum UCB/ERL M96/76)](http://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf): Section 2.3.3 (ternary simulation over $\{0, 1, \Phi\}$; the ternary extension $f(a) = \mathrm{lub}\{f(t) : t \text{ binary}, t \sqsubseteq a\}$ and its table in Figure 2.17, whose $\mathtt{OR}$ gives $1$ on $(1, \Phi)$ and $\Phi$ on $(0, \Phi)$; monotonicity; the correspondence with Scott's Booleans $\{\bot, 0, 1\}$)
