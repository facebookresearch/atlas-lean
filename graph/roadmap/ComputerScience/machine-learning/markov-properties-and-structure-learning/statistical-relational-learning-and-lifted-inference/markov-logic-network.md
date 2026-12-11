# Markov logic network

A Markov logic network attaches a real weight to each formula of a first-order knowledge base. Together with a finite set of constants it determines a log-linear distribution over truth assignments to ground atoms. A finite positive weight favors true groundings of its formula; a negative weight favors false groundings. Neither makes a world impossible.

**Definition (finite relational case).** Fix a finite nonempty domain $C$ of distinct named constants and a function-free relational vocabulary. A Markov logic network assigns a finite real log-weight $w_i$ to each formula $F_i$. A world specifies which ground atoms over $C$ are true. Each assignment of constants to the free variables of $F_i$ gives one grounding; quantifiers inside the resulting sentence range over $C$.

Each grounding is indexed by a tuple in $C^{k_i}$ for a fixed ordering of the $k_i$ distinct free variables. Different variables may receive the same constant; repeated occurrences of one variable must receive the same constant. A closed formula has one grounding (the empty tuple), not one per domain element. For example, if a unary predicate $S$ is true of $s$ constants, the formula $S(x)\wedge S(y)$ has $s^2$ true groundings, including the diagonal; $S(x)\wedge S(x)$ has only $s$.

For this network $L$, the *ground Markov network* $M_{L,C}$ has one binary node for each ground atom, that is, for each predicate of $L$ applied to constants, with value $1$ when the atom is true. It has one feature for each grounding of each $F_i$, with value $1$ when that ground formula is true and weight $w_i$. A *possible world* $x$ is a truth assignment to all ground atoms. Writing $n_i(x)$ for the number of groundings of $F_i$ that are true in $x$, the distribution of $M_{L,C}$ is

$$P(X = x) = \frac{1}{Z} \exp\Big(\sum_{i=1}^{k} w_i\, n_i(x)\Big), \qquad Z = \sum_{x'} \exp\Big(\sum_{i=1}^{k} w_i\, n_i(x')\Big),$$

where $x'$ ranges over the finitely many possible worlds. Since every summand of $Z$ is positive, $Z > 0$. Two ground atoms are adjacent in $M_{L,C}$ exactly when they occur together in some grounding of some $F_i$. The atoms of each ground formula therefore form a clique, and $P$ factorizes over these cliques with potential $e^{w_i}$ raised to the truth value of the ground formula.

**Example.** Take the single weighted formula $1.5 : \mathrm{Smokes}(x) \Rightarrow \mathrm{Cancer}(x)$ with $x$ free and $C = \{A, B\}$. The four ground atoms give $16$ worlds, and $n_1(x) \in \{0, 1, 2\}$ counts the constants $c$ with $\neg\mathrm{Smokes}(c) \lor \mathrm{Cancer}(c)$ true in $x$. Each constant contributes the factor $3e^{1.5} + 1$ independently, so $Z = (3 e^{1.5} + 1)^2$.

Markov logic networks are a modelling formalism. Their weights are parameters fitted to data, not consequences of the logic.

## Depends on

- [Gibbs factorization](../markov-random-fields-gibbs-factorization-and-the/gibbs-factorization.md)

## Proof depends on

None.

## Sources

- P. Beame, G. Van den Broeck, E. Gribkoff and D. Suciu, [Symmetric weighted first-order model counting](https://doi.org/10.1145/2745754.2745760), PODS 2015, pp. 313–328. Example 1.1 and footnote 2 of [arXiv:1412.1505v3](https://arxiv.org/abs/1412.1505v3) give the finite-domain weighting rule and its log-weight convention.
- G. Van den Broeck, N. Taghipour, W. Meert, J. Davis and L. De Raedt, [Lifted probabilistic inference by first-order knowledge compilation](https://doi.org/10.5591/978-1-57735-516-8/IJCAI11-363), IJCAI 2011, pp. 2178–2185, §3.1, Example 2 (p. 2179): a real weight on a formula gives its reified predicate true weight exp(weight) and false weight 1.
- O. Kuželka, [Weighted First-Order Model Counting in the Two-Variable Fragment With Counting Quantifiers](https://doi.org/10.1613/jair.1.12320), *Journal of Artificial Intelligence Research* 70 (2021), 1281–1307, §2.4.1, p. 1286, Eq. (1) (finite-domain Markov logic distribution and groundings, following Richardson and Domingos). The original node-and-feature construction is Richardson and Domingos, “Markov Logic Networks”, *Machine Learning* 62 (2006), Definition 4.1.
