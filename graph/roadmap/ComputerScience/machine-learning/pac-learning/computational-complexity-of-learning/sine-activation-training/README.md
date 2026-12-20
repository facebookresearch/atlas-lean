# Sine activations and the complexity of training

Can a choice of real weights and biases make a given feedforward network meet a cost threshold on a finite rational training set? Hankala, Hannula, Kontinen and Virtema report that when neurons may use either the identity or sine, this [training problem](../neural-network-training-problem.md) is undecidable but belongs to $\Sigma^0_3$ (AAAI 2024, Corollary 20). Their question is about existence of parameters, not convergence of a particular training algorithm.

## From real constraints to training data

- [Existential real arithmetic with additional functions](extended-existential-real-arithmetic.md)
- [Feasibility of flat real constraints](flat-real-constraints.md)
- [Zero total cost characterizes exact training-data fit](zero-cost-exact-fit.md)

The paper states that for any set $\tau$ of unary real functions, training with activations from $\tau$ and the identity is $\exists\mathbb R_\tau$-complete under polynomial-time many-one reductions (Theorem 18). Its route to hardness goes through flat constraint feasibility (Lemma 17). In the proof of Theorem 18 the authors claim that three binary data points suffice to encode the normalized constraints: a variable is represented by an edge weight, and each constraint has its own output. They fix all biases to zero and require exact fit. For the logistic sigmoid $\sigma(x)=1/(1+e^{-x})$, the authors state completeness for existential real arithmetic with exponentiation (Corollary 19), and relate decidability to Tarski's exponential function problem.

## Where the hierarchy bounds come from

- [Effective continuity by rational interval enclosures](effective-continuity.md)
- [Strict existential real arithmetic has enumerable rational solutions](strict-rational-solutions.md)
- [Quadratic equations for a semialgebraic formula](quadratic-encoding.md)
- [A quartic equation for an existential real formula](quartic-equation-normal-form.md)
- [An arithmetical upper bound for existential real arithmetic with sine](sine-theory-upper-bound.md)

The upper bound permits equality. For the lower bound, the authors appeal to existential definability of the natural numbers and the [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md). Under their convention of taking closure under **computable** reductions for Theorem 9, they state $\Sigma^0_1\subseteq\exists\mathbb R_{\sin}\subseteq\Sigma^0_3$ and $\exists\mathbb R^{<}_{\sin}=\Sigma^0_1$. The latter concerns positive existential sentences with strict inequality atoms, not a strict training-error threshold. The [sign and zero problems for one-variable sine expressions](../../../../../Analysis/real-functions/undecidable-problems-for-elementary-functions/sign-and-zeros-of-one-variable-sine-terms.md) give a related undecidability result without a named constant for $\pi$.

## Sources

- T. Hankala, M. Hannula, J. Kontinen and J. Virtema, [Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions](https://ojs.aaai.org/index.php/AAAI/article/download/29118/30114), *Proceedings of the AAAI Conference on Artificial Intelligence* 38(11), 2024, pp. 12278–12285, [DOI](https://doi.org/10.1609/aaai.v38i11.29118). Theorem 9, Definitions 13 and 16, Lemma 17, Theorem 18 and Corollaries 19–20. In [arXiv:2305.11833v1](https://arxiv.org/abs/2305.11833v1) these are Theorem 13, Definitions 18 and 21, Lemma 22, Theorem 23 and Corollaries 24–25, respectively.
- B. Poonen, [Undecidable problems: a sampler](https://math.mit.edu/~poonen/papers/sampler.pdf), in *Interpreting Gödel: Critical Essays*, Cambridge University Press, 2014, §9.1.3, Theorem 9.4 (Laczkovich's one-variable sine expressions).
