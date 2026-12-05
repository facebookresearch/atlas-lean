# A three-variable sentence whose model count is #P₁-complete

The polynomial-time computability of weighted model counts for two-variable sentences does not extend to three variables, unless every counting problem over a unary alphabet in $\#P$ is solvable in polynomial time.

**Theorem.** There is a first-order sentence $\Theta_1$, using exactly three variables, such that the function $n \mapsto \mathrm{FOMC}(\Theta_1, n)$, the number of models of $\Theta_1$ with domain $[n]$ and the input $n$ given in unary, is $\#P_1$-complete.

Here $\#P_1$ is the class of functions in $\#P$ whose inputs are words over a one-letter alphabet. That is, $f(1^n)$ counts the accepting computations of a polynomial-time nondeterministic machine on input $1^n$. A function $f$ is $\#P_1$-hard if every $g \in \#P_1$ is computable in polynomial time with an oracle for $f$, and $\#P_1$-complete if it is also in $\#P_1$. For membership in $\#P_1$, fix an order on the ground atoms of the vocabulary. On $1^n$, guess **one bit per atom in that order** and then evaluate $\Phi$ deterministically in the resulting labelled structure. There is precisely one computation path per world; it accepts exactly when the world satisfies $\Phi$. Fixed predicate arities bound the number of guesses polynomially in $n$, and a fixed formula can be evaluated by ranging each quantified variable over $[n]$ in polynomial time. Guessing witnesses for existential quantifiers instead could count the same world several times.

**Consequences.**

- There is a positive clause without equality, and dually a conjunctive query, whose symmetric weighted model count is $\#P_1$-hard.
- Unless $\#P_1$ is contained in polynomial time, the polynomial-time result for two-variable sentences does not extend to $\mathrm{FO}^k$ for any $k > 2$.

**Proof sketch.** (1) Lemma 3.8: build a counting Turing machine U₁ with unary input that runs in linear time and computes a #P₁-hard function f. It decodes n = e(i, j) and simulates the i-th clocked #P₁ machine on input j, with a pairing function chosen so that the simulation stays linear. (2) Lemma 3.9: a counting machine with unary input running in time O(n^a) is simulated by an FO^{3a} sentence Φ with f(n) = FOMC(Φ, n)/n!. The n! accounts for the orderings of [n] used to encode time and tape positions, following Libkin's construction modified to stay within 3a variables. (3) Applying Lemma 3.9 with a = 1 to U₁ gives Θ₁ in FO³, and membership in #P₁ follows from the lineage argument. The detailed construction of U₁ and of the FO³ simulation (Appendix B) is the substantive part not reproduced here.

## Depends on

- [Weighted first-order model count](weighted-first-order-model-count.md)
- [The counting class $\#P$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sharp-p.md)

## Proof depends on

- [Weighted first-order model count](weighted-first-order-model-count.md)
- [The counting class $\#P$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sharp-p.md)

## Sources

- P. Beame, G. Van den Broeck, E. Gribkoff and D. Suciu, "Symmetric weighted first-order model counting", in *Proceedings of the 34th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2015)*, ACM, 2015, 313–328, [doi:10.1145/2745754.2745760](https://doi.org/10.1145/2745754.2745760); locators in [arXiv:1412.1505v3](https://arxiv.org/abs/1412.1505v3). Section 3.1, Theorem 3.1 and Corollary 3.2; Section 3.3 (proof of Theorem 3.1, definition of #P₁-hardness and completeness); Appendix B (the sentence Θ₁).
