# Embedding Boolean modal fixed points and PCTL in the threshold μp-calculus

A different way to make the μ-calculus probabilistic keeps probabilistic thresholds, as in PCTL, as primitive operations.

The resulting μp-calculus is two-sorted: quantitative formulas take values in $[0,1]$, and a threshold quantifier turns them into qualitative formulas with values in $\{0,1\}$. It expresses PCTL by the same fixed-point unfoldings that encode CTL in the ordinary μ-calculus.

**Markov chains.** A Kripke structure is $K=\langle S,R,L,s_0\rangle$ with a countable set $S$ of locations, a relation $R\subseteq S\times S$ with $R(s)$ finite for each $s$, a labelling $L$ of atomic propositions by sets of locations, and an initial location. A Markov chain is $M=\langle K,\mathbf{P}\rangle$ with $\mathbf{P}:R\to(0,1]$ and $\sum_{(s,s')\in R}\mathbf{P}(s,s')=1$ for every $s$; it is a discrete-time Markov chain whose transition probabilities are positive exactly on $R$.

**μp-calculus.** With bounds $J\in\{>,\ge\}\times[0,1]$, qualitative formulas $\Psi$ and quantitative formulas $\Phi$ are

- $\Psi ::= p_i \mid \neg p_i \mid \Psi_1\vee\Psi_2 \mid \Psi_1\wedge\Psi_2 \mid [\Phi]_J \mid \nu X_i.\Psi \mid \mu X_i.\Psi$,
- $\Phi ::= \Psi \mid X_i \mid \Phi_1\vee\Phi_2 \mid \Phi_1\wedge\Phi_2 \mid \Diamond\Phi \mid \Box\Phi \mid \bigcirc\Phi \mid \nu X_i.\Phi \mid \mu X_i.\Phi$;

variables are quantitative, and a closed qualitative formula is called a formula. For an interpretation $\rho$ assigning to each variable a function $S\to[0,1]$: atoms are characteristic functions ($\neg p_i$ gives $1-\chi_{L(p_i)}$); $\vee,\wedge$ are pointwise $\max,\min$; $\Diamond$ and $\Box$ take the maximum and minimum over $R$-successors; $[\![\bigcirc\varphi]\!]_\rho(s)=\sum_{s'}\mathbf{P}(s,s')[\![\varphi]\!]_\rho(s')$; $[\![[\varphi]_J]\!]_\rho(s)$ is $1$ if $[\![\varphi]\!]_\rho(s)$ satisfies the bound $J$ (that is, exceeds $p$, or is at least $p$, for $J=({>},p)$ or $({\ge},p)$) and $0$ otherwise; $\mu$ and $\nu$ are the least and greatest fixed points of the monotone maps $f\mapsto[\![\varphi]\!]_{\rho[f/X]}$ on $[0,1]^S$. Every qualitative formula takes values in $\{0,1\}$, and the calculus is closed under negation, with $[\cdot]_{>1-p}$ dual to $[\cdot]_{\ge p}$ and $[\cdot]_{\ge1-p}$ dual to $[\cdot]_{>p}$.

**Boolean μ-calculus.** Its formulas are $\varphi ::= p_i \mid \neg p_i \mid X_i \mid \Diamond\varphi \mid \Box\varphi \mid \varphi_1\vee\varphi_2 \mid \varphi_1\wedge\varphi_2 \mid \mu X_i.\varphi \mid \nu X_i.\varphi$, interpreted over $K$ relative to an assignment $\rho$ of $\{0,1\}$-valued functions on $S$ to variables, with the same clauses as above restricted to $\{0,1\}$.

**PCTL in positive form.** State formulas $\phi$ and path formulas $\psi$ are
$\phi ::= p_i \mid \neg p_i \mid \phi_1\vee\phi_2 \mid \phi_1\wedge\phi_2 \mid \mathbb{P}_J(\psi)$ and $\psi ::= \bigcirc\phi \mid \phi_1\,\mathsf{U}\,\phi_2 \mid \phi_1\,\mathsf{W}\,\phi_2$,
with $J\in\{>,\ge\}\times[0,1]$. An infinite path $\pi=s_0s_1\cdots$ satisfies $\bigcirc\phi$ if $s_1\models\phi$; $\phi_1\,\mathsf{U}\,\phi_2$ if $s_i\models\phi_2$ for some $i$ and $s_j\models\phi_1$ for all $j<i$; and $\phi_1\,\mathsf{W}\,\phi_2$ if it satisfies $\phi_1\,\mathsf{U}\,\phi_2$ or $s_i\models\phi_1$ for every $i$. A state $s$ satisfies $\mathbb{P}_J(\psi)$ if the probability, under the path measure of $M$ from $s$, of the set of paths satisfying $\psi$ satisfies the bound $J$. This differs from the presentation of PCTL over Markov decision processes with adversaries, which allows arbitrary negation, bounds $\le,<,\ge,>$ and bounded until $\mathsf{U}^{\le k}$ but has no weak until: here negation is restricted to atoms, only lower bounds occur, there is no bounded until, and weak until is primitive.

**Theorem.**

1. *Boolean μ-calculus.* Let $p(\cdot)$ replace $\Diamond\psi$ by $[\bigcirc\psi]_{>0}$ and $\Box\psi$ by $[\bigcirc\psi]_{\ge1}$ and act homomorphically otherwise, with $p(X)=X$. For every Boolean μ-calculus formula $\varphi$, every Markov chain $M$ with underlying Kripke structure $K$ and every assignment $\rho$ of $\{0,1\}$-valued functions to the variables, $[\![p(\varphi)]\!]^{M}_\rho=[\![\varphi]\!]^{K}_\rho$. Since variables are quantitative, $p(\varphi)$ is in general a quantitative μp-formula even when $\varphi$ is closed; for example $p(\nu X.(p_1\wedge X))=\nu X.(p_1\wedge X)$.
2. *PCTL.* Translate PCTL formulas by $t(\mathbb{P}_J(\psi))=[t(\psi)]_J$, $t(\bigcirc\phi)=\bigcirc t(\phi)$, $t(\phi_1\,\mathsf{U}\,\phi_2)=\mu X.\,t(\phi_2)\vee(t(\phi_1)\wedge\bigcirc X)$, $t(\phi_1\,\mathsf{W}\,\phi_2)=\nu X.\,t(\phi_2)\vee(t(\phi_1)\wedge\bigcirc X)$, and homomorphically on atoms, negated atoms, $\vee$ and $\wedge$. Then for every Markov chain $M$ and PCTL state formula $\phi$, the set of states satisfying $\phi$ is the set where $t(\phi)$, a closed qualitative μp-formula, has value $1$.

## Depends on

- [Discrete-time Markov chains](../../../temporal-logic/probabilistic-model-checking/discrete-time-markov-chains.md)
- [PCTL](../../../temporal-logic/probabilistic-model-checking/pctl.md)
- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Satisfaction in the modal μ-calculus](../sat.md)
- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [Greatest fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Proof depends on

- [The least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Expansion

Part 2 needs, for countable finitely branching Markov chains, the characterization of the probability of $\phi_1\,\mathsf{U}\,\phi_2$ as the least fixed point, and of $\phi_1\,\mathsf{W}\,\phi_2$ as the greatest fixed point, of the map $f\mapsto\chi_{\phi_2}+\chi_{\phi_1\wedge\neg\phi_2}\cdot\sum_{s'}\mathbf{P}(\cdot,s')f(s')$ on $[0,1]^S$. A good expansion separates the induction on Boolean modal formulas (part 1), the next-step probability, and these two fixed-point characterizations into their own pages and lists them as proof prerequisites. No game-solving or complexity result is needed here.

## Sources

- P. Castro, C. Kilmurray and N. Piterman, "Tractable probabilistic μ-calculus that expresses probabilistic temporal logics", in *32nd Symposium on Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, Schloss Dagstuhl, 2015, 211–223, doi:[10.4230/LIPIcs.STACS.2015.211](https://doi.org/10.4230/LIPIcs.STACS.2015.211), §2 (Kripke structures with finite successor sets; Markov chains; PCTL in positive form with weak until, where W 'allows the first operand to hold forever', and bounds $J=\{>,\ge\}\times[0,1]$; the Boolean μ-calculus and its assignments), §3 (syntax (1) and semantics of the μp-calculus; monotonicity and Knaster–Tarski; negation by dual bounds; Lemma 1), §3.1 (translation p and Lemma 2, stated for an assignment ρ), §3.2 (translation t and Lemma 3; the source prints the conjunction clause as $t(\psi_2)\wedge t(\psi_2)$, an evident slip for the homomorphic clause used here).
- V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, "Automated verification techniques for probabilistic systems", *Formal Methods for Eternal Networked Software Systems (SFM 2011)*, LNCS 6659, Springer, 2011, authors' copy [source text](https://www.prismmodelchecker.org/papers/sfm11.pdf), §6.1, Definitions 12 and 13 (PCTL with next, bounded until and until over Markov decision processes with adversaries; path semantics of next and until; on a DTMC no adversaries are needed).
