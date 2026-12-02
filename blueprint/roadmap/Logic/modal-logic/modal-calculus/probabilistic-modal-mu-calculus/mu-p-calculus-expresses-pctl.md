# Embedding Boolean modal fixed points and PCTL in the threshold μp-calculus

A different way to make the μ-calculus probabilistic keeps probabilistic thresholds, as in PCTL, as primitive operations. The resulting μp-calculus is two-sorted: quantitative formulas take values in $[0,1]$, and a threshold quantifier turns them into qualitative formulas with values in $\{0,1\}$. It expresses PCTL by the same fixed-point unfoldings that encode CTL in the ordinary μ-calculus.

**Markov chains.** A Kripke structure is $K=\langle S,R,L,s_0\rangle$ with a countable set $S$ of locations, a relation $R\subseteq S\times S$ with $R(s)$ finite for each $s$, a labelling $L$ of atomic propositions by sets of locations, and an initial location. A Markov chain is $M=\langle K,\mathbf{P}\rangle$ with $\mathbf{P}:R\to(0,1]$ and $\sum_{(s,s')\in R}\mathbf{P}(s,s')=1$ for every $s$.

**Syntax.** With bounds $J\in\{>,\ge\}\times[0,1]$, qualitative formulas $\Psi$ and quantitative formulas $\Phi$ are

- $\Psi ::= p_i \mid \neg p_i \mid \Psi_1\vee\Psi_2 \mid \Psi_1\wedge\Psi_2 \mid [\Phi]_J \mid \nu X_i.\Psi \mid \mu X_i.\Psi$,
- $\Phi ::= \Psi \mid X_i \mid \Phi_1\vee\Phi_2 \mid \Phi_1\wedge\Phi_2 \mid \Diamond\Phi \mid \Box\Phi \mid \bigcirc\Phi \mid \nu X_i.\Phi \mid \mu X_i.\Phi$;

a formula is a closed qualitative formula.

**Semantics.** For $\rho$ assigning to each variable a function $S\to[0,1]$: atoms are characteristic functions ($\neg p_i$ gives $1-\chi_{L(p_i)}$); $\vee,\wedge$ are pointwise $\max,\min$; $\Diamond$ and $\Box$ take the maximum and minimum over $R$-successors; $[\![\bigcirc\varphi]\!](s)=\sum_{s'}\mathbf{P}(s,s')[\![\varphi]\!](s')$; $[\![[\varphi]_J]\!](s)$ is $1$ if $[\![\varphi]\!](s)$ satisfies the bound $J$ and $0$ otherwise; $\mu$ and $\nu$ are least and greatest fixed points, which exist because every operator is monotone. Every qualitative formula takes values in $\{0,1\}$, and the calculus is closed under negation, with $[\cdot]_{>1-p}$ dual to $[\cdot]_{\ge p}$ and $[\cdot]_{\ge1-p}$ dual to $[\cdot]_{>p}$.

**Theorem.**

1. *Ordinary μ-calculus.* Replacing $\Diamond\psi$ by $[\bigcirc\psi]_{>0}$ and $\Box\psi$ by $[\bigcirc\psi]_{\ge1}$ throughout a formula of the Boolean μ-calculus gives a μp-formula with the same value on every Markov chain as the original has on its underlying Kripke structure.
2. *PCTL.* Translate PCTL formulas in positive form (negation only on atoms, bounds $J$, next, until and weak until) by $t(\mathbb{P}_J(\psi))=[t(\psi)]_J$, $t(\bigcirc\psi)=\bigcirc t(\psi)$, $t(\psi_1\,\mathsf{U}\,\psi_2)=\mu X.\,t(\psi_2)\vee(t(\psi_1)\wedge\bigcirc X)$, $t(\psi_1\,\mathsf{W}\,\psi_2)=\nu X.\,t(\psi_2)\vee(t(\psi_1)\wedge\bigcirc X)$, homomorphically on atoms, $\vee$ and $\wedge$. Then for every Markov chain $M$ and PCTL formula $\varphi$, the set of states satisfying $\varphi$ is the set where $t(\varphi)$ has value $1$.

## Depends on

- [The probabilistic (quantitative) modal μ-calculus pLμ](probabilistic-modal-mu-calculus.md)
- [PCTL](../../../temporal-logic/probabilistic-model-checking/pctl.md)
- [Discrete-time Markov chains](../../../temporal-logic/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Satisfaction in the modal μ-calculus](../sat.md)

## Proof depends on

- [The probabilistic (quantitative) modal μ-calculus pLμ](probabilistic-modal-mu-calculus.md)
- [PCTL](../../../temporal-logic/probabilistic-model-checking/pctl.md)
- [Discrete-time Markov chains](../../../temporal-logic/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Satisfaction in the modal μ-calculus](../sat.md)

## Expansion

Separate the induction on Boolean modal formulas, the calculation of next-step probabilities, and the least- and greatest-fixed-point characterizations of until and weak until. No game-solving or complexity result is needed here.

## Sources

- P. Castro, C. Kilmurray and N. Piterman, "Tractable probabilistic μ-calculus that expresses probabilistic temporal logics", in *32nd Symposium on Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, Schloss Dagstuhl, 2015, 211–223, doi:[10.4230/LIPIcs.STACS.2015.211](https://doi.org/10.4230/LIPIcs.STACS.2015.211), §2 (Kripke structures, Markov chains, PCTL in positive form, Boolean μ-calculus), §3 (syntax (1) and semantics of the μp-calculus; monotonicity and Knaster–Tarski; negation by dual bounds; Lemma 1), §3.1 (translation p and Lemma 2), §3.2 (translation t and Lemma 3).
