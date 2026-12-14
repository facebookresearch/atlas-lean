# Afrati-Cosmadakis-Yannakakis: Datalog with inequalities does not capture monotone PTIME

Datalog with inequalities expresses only polynomial-time queries preserved under injective homomorphisms, yet not all of them: an explicit matching query over a four-relation signature is a separating example, by the monotone-circuit method of Afrati, Cosmadakis and Yannakakis and Razborov's lower bound.

**Theorem (Afrati, Cosmadakis and Yannakakis, 1995; Razborov, 1985).** A Boolean query $Q$ on finite structures of a relational signature, closed under isomorphism, is *preserved under injective homomorphisms* if $\mathfrak A \in Q$ and an injective homomorphism $h : \mathfrak A \to \mathfrak B$ imply $\mathfrak B \in Q$; equivalently, $Q$ is closed under adding tuples to relations and adding new elements. Let $\mathrm{Datalog}(\ne)$ be Datalog whose rule bodies may also contain inequality atoms $x \ne y$, with a designated nullary goal predicate.

1. Every $\mathrm{Datalog}(\ne)$ query is computable in polynomial time and preserved under injective homomorphisms.
2. Let $\sigma$ consist of binary relations $S$ and $E$ and unary relations $\mathrm{St}$ and $\mathrm{En}$. A $\sigma$-structure is *bad* if it contains one of the patterns $S(x, y) \wedge S(x, z) \wedge y \ne z$, $S(y, x) \wedge S(z, x) \wedge y \ne z$, $\mathrm{St}(x) \wedge \mathrm{St}(y) \wedge x \ne y$, $\mathrm{En}(x) \wedge \mathrm{En}(y) \wedge x \ne y$, $\mathrm{St}(x) \wedge S(y, x)$, or $\mathrm{En}(x) \wedge S(x, y)$, and *clean* otherwise. Let $Q_{\mathrm{PM}}$ hold in $\mathfrak A$ if $\mathfrak A$ is bad, or if $\mathfrak A$ is clean, has an $\mathrm{St}$-element $s$ and an $\mathrm{En}$-element $t$, the $S$-path $s = c_1, c_2, \dots, c_m = t$ from $s$ reaches $t$, and the undirected graph on $\{c_1, \dots, c_m\}$ with an edge $\{c_i, c_j\}$ ($i \ne j$) whenever $E(c_i, c_j)$ or $E(c_j, c_i)$ has a perfect matching. Then $Q_{\mathrm{PM}}$ is computable in polynomial time and preserved under injective homomorphisms, but is not expressible in $\mathrm{Datalog}(\ne)$.

## Expansion

For part 1, bottom-up evaluation reaches its fixpoint in polynomially many stages of polynomial cost. Preservation is proved by induction on the stages: under an injective homomorphism every rule instantiation maps to a rule instantiation, because relational atoms are preserved by all homomorphisms and $x \ne y$ is preserved by injective ones. A collapsing homomorphism can destroy an inequality, which is why preservation under arbitrary homomorphisms is not the invariant.

For part 2, polynomial time is direct: the bad patterns have at most three variables, the path from $s$ is followed deterministically in a clean structure, and a perfect matching is found by Edmonds' algorithm. For preservation, let $\mathfrak A \in Q_{\mathrm{PM}}$ and $h : \mathfrak A \to \mathfrak B$ be injective. Bad patterns are existential positive formulas with inequalities, so $\mathfrak B$ is bad if $\mathfrak A$ is. Otherwise $\mathfrak A$ and $\mathfrak B$ are clean, the image of the $S$-path from $s$ to $t$ is an $S$-path in $\mathfrak B$, and since $S^{\mathfrak B}$ is a partial injection in which $h(s)$ has no predecessor and $h(t)$ no successor, it is the unique such path; the image of the matching is a perfect matching of the new path's graph, since $E$ only grows. For non-expressibility, a $\mathrm{Datalog}(\ne)$ program with at most $k$ variables per rule, evaluated on structures with universe $\{1, \dots, N\}$, unfolds stage by stage into a monotone circuit of size polynomial in $N$ whose inputs are the possible tuples. Inequality atoms between concrete elements become constants, and the fixpoint is reached within $N^{O(k)}$ stages for every input. Take $N = 2n$, set $S = \{(i, i+1) : i < 2n\}$, $\mathrm{St} = \{1\}$ and $\mathrm{En} = \{2n\}$, and keep only the inputs $E(i, n + j)$ for $1 \le i, j \le n$, all other $E$-inputs set to $0$. These structures are clean, and on them $Q_{\mathrm{PM}}$ is the existence of a perfect matching in the bipartite graph given by the remaining inputs. Substituting constants into a monotone circuit keeps it monotone, so a $\mathrm{Datalog}(\ne)$ program for $Q_{\mathrm{PM}}$ would give polynomial-size monotone circuits for bipartite perfect matching, contradicting Razborov's $n^{\Omega(\log n)}$ lower bound. Converting unbounded fan-in to fan-in two costs only a polynomial factor.

This monotone-circuit reduction is the method that Afrati, Cosmadakis and Yannakakis introduced, as their abstract states; the explicit query above is a self-contained instance of it for exactly the $\mathrm{Datalog}(\ne)$ model and is not claimed to be one of the paper's own examples. Their second technique, a pumping lemma for Datalog queries testing path lengths, is not used here; Dawar and Kreutzer later reproved a weaker form of it for acyclic graphs.

Key unstated prerequisites needed before this node is ready for formalization:

- Injective homomorphisms between finite structures and preservation of existential positive formulas with inequalities.
- Stage-wise evaluation of $\mathrm{Datalog}(\ne)$, its polynomial bound, and its unfolding into monotone circuits on a fixed universe.
- Polynomial-time perfect matching in general graphs (Edmonds' algorithm).
- Razborov's superpolynomial monotone circuit lower bound for bipartite perfect matching.

## Depends on

- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)
- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)

## Proof depends on

- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)
- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Monotone circuits for bipartite perfect matching need superpolynomial size](../../../TheoryOfComputation/circuit-complexity/monotone-perfect-matching-lower-bound/monotone-circuit-lower-bound-for-perfect-matching.md)

## Sources

- F. Afrati, S. S. Cosmadakis and M. Yannakakis, "On Datalog vs. polynomial time", Journal of Computer and System Sciences 51(2) (1995), pp. 177–196, [doi:10.1006/jcss.1995.1060](https://doi.org/10.1006/jcss.1995.1060) (as stated in the abstract: certain monotone polynomial-time queries are not expressible in variants of Datalog, proved via monotone circuit lower bounds and a pumping lemma; the full text was not available, so no theorem number is given).
- A. A. Razborov, "Lower bounds on monotone complexity of the logical permanent", Mathematical Notes of the Academy of Sciences of the USSR 37(6) (1985), pp. 485–493, [doi:10.1007/BF01157687](https://doi.org/10.1007/BF01157687) (the $n^{\Omega(\log n)}$ monotone circuit lower bound for bipartite perfect matching).
- A. Dawar and S. Kreutzer, "On Datalog vs. LFP", Automata, Languages and Programming (ICALP 2008), Lecture Notes in Computer Science 5126, Springer (2008), pp. 160–171, [doi:10.1007/978-3-540-70583-3_14](https://doi.org/10.1007/978-3-540-70583-3_14) (Lemma 5.2 and the discussion in §5 of the Afrati–Cosmadakis–Yannakakis pumping lemma, numbering of the author copy [https://ora.ox.ac.uk/objects/uuid:73527af8-31b9-4108-a07d-058967ba97e4](https://ora.ox.ac.uk/objects/uuid:73527af8-31b9-4108-a07d-058967ba97e4)).
