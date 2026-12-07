# A three-variable sentence whose model count is #P₁-complete

The polynomial-time computability of weighted model counts for two-variable sentences does not extend to three variables, unless every counting problem over a unary alphabet in $\#P$ is solvable in polynomial time.

**Theorem.** There is a first-order sentence $\Theta_1$, using at most three distinct variables, such that the function $n \mapsto \mathrm{FOMC}(\Theta_1, n)$, the number of models of $\Theta_1$ with domain $[n]$ and the input $n$ given in unary, is $\#P_1$-complete.

Here $\#P_1$ is the class of functions in $\#P$ whose inputs are words over a one-letter alphabet. That is, $f(1^n)$ counts the accepting computations of a polynomial-time nondeterministic machine on input $1^n$. A function $f$ is $\#P_1$-hard if every $g \in \#P_1$ is computable in polynomial time with an oracle for $f$, and $\#P_1$-complete if it is also in $\#P_1$.

**Consequences.**

- There is a positive clause without equality, and dually a conjunctive query, whose symmetric weighted model count is $\#P_1$-hard.
- Unless $\#P_1$ is contained in polynomial time, the polynomial-time result for two-variable sentences does not extend to $\mathrm{FO}^k$ for any $k > 2$.

**Proof sketch.** (1) Lemma 3.8: build a counting Turing machine U₁ with unary input that runs in linear time and computes a #P₁-hard function f. It decodes n = e(i, j) and simulates the i-th polynomial-time-bounded #P₁ machine on input j, with a pairing function chosen so that the simulation stays linear. (2) Lemma 3.9: a counting machine with unary input running in time O(n^a) is simulated by an FO^{3a} sentence Φ with f(n) = FOMC(Φ, n)/n!. The factor n! counts the orderings of the labelled domain used to encode time and tape positions. Appendix B spells out the linear-time case; the higher-arity timestamp construction is cited in §3.3. (3) Applying Lemma 3.9 with a = 1 to U₁ gives Θ₁ in FO³, and therefore #P₁-hardness. Membership is the immediate upper bound noted in the introduction; an explicit machine is given in the Expansion. The detailed construction of U₁ and of the FO³ simulation (Appendix B) is the substantive part not reproduced here.

## Depends on

- [Weighted first-order model count](weighted-first-order-model-count.md)
- [The counting class $\#P$](../../../../TheoryOfComputation/structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-06/sharp-p.md)

## Proof depends on

- [Weighted first-order model count](weighted-first-order-model-count.md)
- [The counting class $\#P$](../../../../TheoryOfComputation/structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-06/sharp-p.md)

## Expansion

The following is an explicit derivation of the membership claim, not a separate construction stated in the source. For membership in $\#P_1$, fix an order on the ground atoms of the vocabulary. On $1^n$, guess **one bit per atom in that order** and then evaluate $\Theta_1$ deterministically in the resulting labelled structure. There is precisely one computation path per world; it accepts exactly when the world satisfies $\Theta_1$. Fixed predicate arities bound the number of guesses polynomially in $n$, and a fixed formula can be evaluated by ranging each quantified variable over $[n]$ in polynomial time. Guessing witnesses for existential quantifiers instead could count the same world several times.

## Sources

- P. Beame, G. Van den Broeck, E. Gribkoff and D. Suciu, "Symmetric weighted first-order model counting", in *Proceedings of the 34th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2015)*, ACM, 2015, 313–328, [doi:10.1145/2745754.2745760](https://doi.org/10.1145/2745754.2745760); locators in [arXiv:1412.1505v3](https://arxiv.org/abs/1412.1505v3). Manuscript p. 2 (unary input and membership); §3.1, p. 5, Theorem 3.1 and Corollary 3.2 (positive clause, dual query and the boundary beyond two variables); §3.3, pp. 7–8, Lemmas 3.8–3.9 (hardness and the factorial normalization); Appendix B, pp. 13–15 (construction).
- O. Kuželka, [Weighted First-Order Model Counting in the Two-Variable Fragment With Counting Quantifiers](https://doi.org/10.1613/jair.1.12320), *Journal of Artificial Intelligence Research* 70 (2021), 1281–1307, §2.4, p. 1285 (the polynomial-time boundary beyond two variables, crediting Beame et al.).
