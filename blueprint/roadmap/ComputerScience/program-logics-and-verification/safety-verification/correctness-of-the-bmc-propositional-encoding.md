# Correctness of the BMC propositional encoding

Bounded model checking reduces the question whether an existential LTL property has a witness of bound $k$ in a finite Kripke structure to propositional satisfiability. This page concerns the propositional formula $[\![M, f]\!]_k$ built for that purpose and how it relates to the bounded semantics $\models_k$.

Let $M = (S, I, T, L)$ be a finite Kripke structure with initial states. $S$ is a finite set of states, encoded by Boolean vectors, and $I \subseteq S$ is the set of initial states. $T \subseteq S \times S$ is the transition relation, in which every state has a successor, and $L$ labels each state with the atomic propositions true in it. We write $s \to s'$ for $(s, s') \in T$. A path is an infinite sequence $\pi = (s_0, s_1, \dots)$ of states with $s_i \to s_{i+1}$ for all $i$. Let $f$ be an LTL formula.

**LTL and its semantics.** LTL formulas are built from atomic propositions $p$ with $\neg$, $\wedge$, $\vee$ and the temporal operators $\mathbf{X}$ (next), $\mathbf{F}$ (eventually), $\mathbf{G}$ (always), $\mathbf{U}$ (until) and $\mathbf{R}$ (release). For a path $\pi = (s_0, s_1, \dots)$ and $i \ge 0$:

- $\pi \models^i p$ if and only if $p \in L(s_i)$, and $\pi \models^i \neg g$ if and only if not $\pi \models^i g$;
- $\pi \models^i g \wedge h$ if and only if $\pi \models^i g$ and $\pi \models^i h$, and $\pi \models^i g \vee h$ if and only if $\pi \models^i g$ or $\pi \models^i h$;
- $\pi \models^i \mathbf{X} g$ if and only if $\pi \models^{i+1} g$;
- $\pi \models^i \mathbf{F} g$ if and only if $\pi \models^j g$ for some $j \ge i$, and $\pi \models^i \mathbf{G} g$ if and only if $\pi \models^j g$ for all $j \ge i$;
- $\pi \models^i g \,\mathbf{U}\, h$ if and only if, for some $j \ge i$, $\pi \models^j h$ holds and $\pi \models^n g$ holds for all $i \le n < j$;
- $\pi \models^i g \,\mathbf{R}\, h$ if and only if $\pi \models^j h$ for all $j \ge i$, or, for some $j \ge i$, $\pi \models^j g$ holds and $\pi \models^n h$ holds for all $i \le n \le j$.

$\pi \models f$ means $\pi \models^0 f$.

**Negation normal form.** The negation normal form $\mathrm{nnf}(f)$ of $f$ is the formula obtained from $f$ by pushing negations inward with $\neg\neg g = g$, $\neg(g \wedge h) = \neg g \vee \neg h$, $\neg(g \vee h) = \neg g \wedge \neg h$, $\neg \mathbf{X} g = \mathbf{X} \neg g$, $\neg \mathbf{F} g = \mathbf{G} \neg g$, $\neg \mathbf{G} g = \mathbf{F} \neg g$, $\neg(g \,\mathbf{U}\, h) = \neg g \,\mathbf{R}\, \neg h$ and $\neg(g \,\mathbf{R}\, h) = \neg g \,\mathbf{U}\, \neg h$, so that negations occur only in front of atomic propositions.

**Bounded semantics.** Fix $k \ge 0$ and let $\sigma = s_0, \dots, s_k$ be a finite sequence of states with $s_i \to s_{i+1}$ for all $i < k$. For $l \le k$, $\sigma$ is read as a $(k, l)$-loop when $s_k \to s_l$. Its $(k, l)$-extension is then the infinite path $\sigma_l = u \cdot v^\omega$ with $u = (s_0, \dots, s_{l-1})$ and $v = (s_l, \dots, s_k)$, which is a path of $M$ because $s_k \to s_l$.

- If $s_k \to s_l$ for some $l \le k$, then $\sigma \models_k f$ holds if and only if $\sigma_l \models f$ for some $l \le k$ with $s_k \to s_l$.
- Otherwise $\sigma$ is read as a prefix with no final back-loop, in which earlier states may repeat but $s_k$ has no transition to any $s_l$ with $l \le k$. Then $\sigma \models_k f$ means $\sigma \models_k^0 \mathrm{nnf}(f)$, where for formulas $g$, $h$ in negation normal form and $0 \le i \le k$:
  - $\sigma \models_k^i p$ if and only if $p \in L(s_i)$, and $\sigma \models_k^i \neg p$ if and only if $p \notin L(s_i)$;
  - $\sigma \models_k^i g \wedge h$ if and only if $\sigma \models_k^i g$ and $\sigma \models_k^i h$, and $\sigma \models_k^i g \vee h$ if and only if $\sigma \models_k^i g$ or $\sigma \models_k^i h$;
  - $\sigma \models_k^i \mathbf{G} g$ never holds;
  - $\sigma \models_k^i \mathbf{F} g$ if and only if $\sigma \models_k^j g$ for some $i \le j \le k$;
  - $\sigma \models_k^i \mathbf{X} g$ if and only if $i < k$ and $\sigma \models_k^{i+1} g$;
  - $\sigma \models_k^i g \,\mathbf{U}\, h$ if and only if, for some $i \le j \le k$, $\sigma \models_k^j h$ holds and $\sigma \models_k^n g$ holds for all $i \le n < j$;
  - $\sigma \models_k^i g \,\mathbf{R}\, h$ if and only if, for some $i \le j \le k$, $\sigma \models_k^j g$ holds and $\sigma \models_k^n h$ holds for all $i \le n \le j$.

$M \models_k \mathbf{E} f$ means that $\sigma \models_k f$ for some such sequence $\sigma = s_0, \dots, s_k$ with $s_0 \in I$.

**Propositional setting.** For the bound $k$, let $s_0, \dots, s_k$ be $k + 1$ vectors of state variables. $I(s)$ is the propositional predicate of the initial states: it holds exactly when the vector $s$ encodes a state in $I$. $T(s, s')$ is the propositional predicate of the transition relation: it holds exactly when $s \to s'$. For an atomic proposition $p$, $p(s_i)$ is its propositional encoding on $s_i$, true exactly when $p \in L(s_i)$. A propositional formula is satisfiable if some assignment of truth values to its variables makes it true.

**Components of the encoding.**

- The unfolding of the transition relation is $[\![M]\!]_k := I(s_0) \wedge \bigwedge_{i=0}^{k-1} T(s_i, s_{i+1})$.
- The loop condition for $(k, l)$ is ${}_l L_k := T(s_k, s_l)$. With $L_k := \bigvee_{l=0}^{k} {}_l L_k$, the no-back-loop condition is $\neg L_k$.
- For formulas $g$, $h$ in negation normal form, the bounded translation without a loop, $[\![g]\!]_k^i$ for $0 \le i \le k$, is defined as follows: $[\![p]\!]_k^i = p(s_i)$; $[\![\neg p]\!]_k^i = \neg p(s_i)$; $\wedge$ and $\vee$ are translated componentwise; $[\![\mathbf{G} g]\!]_k^i = \mathit{false}$; $[\![\mathbf{F} g]\!]_k^i = \bigvee_{j=i}^{k} [\![g]\!]_k^j$; $[\![\mathbf{X} g]\!]_k^i = [\![g]\!]_k^{i+1}$ if $i < k$ and $\mathit{false}$ otherwise; $[\![g \,\mathbf{U}\, h]\!]_k^i = \bigvee_{j=i}^{k} \big([\![h]\!]_k^j \wedge \bigwedge_{n=i}^{j-1} [\![g]\!]_k^n\big)$; and $[\![g \,\mathbf{R}\, h]\!]_k^i = \bigvee_{j=i}^{k} \big([\![g]\!]_k^j \wedge \bigwedge_{n=i}^{j} [\![h]\!]_k^n\big)$.
- For formulas $g$, $h$ in negation normal form, the translation for the $(k, l)$-loop, ${}_l[\![g]\!]_k^i$, uses $\mathrm{succ}(i) = i + 1$ for $i < k$ and $\mathrm{succ}(k) = l$. It is defined as follows: ${}_l[\![p]\!]_k^i = p(s_i)$; ${}_l[\![\neg p]\!]_k^i = \neg p(s_i)$; $\wedge$ and $\vee$ are translated componentwise; ${}_l[\![\mathbf{G} g]\!]_k^i = \bigwedge_{j=\min(i,l)}^{k} {}_l[\![g]\!]_k^j$; ${}_l[\![\mathbf{F} g]\!]_k^i = \bigvee_{j=\min(i,l)}^{k} {}_l[\![g]\!]_k^j$; ${}_l[\![\mathbf{X} g]\!]_k^i = {}_l[\![g]\!]_k^{\mathrm{succ}(i)}$. The until and release clauses are ${}_l[\![g \,\mathbf{U}\, h]\!]_k^i = \bigvee_{j=i}^{k} \big({}_l[\![h]\!]_k^j \wedge \bigwedge_{n=i}^{j-1} {}_l[\![g]\!]_k^n\big) \vee \bigvee_{j=l}^{i-1} \big({}_l[\![h]\!]_k^j \wedge \bigwedge_{n=i}^{k} {}_l[\![g]\!]_k^n \wedge \bigwedge_{n=l}^{j-1} {}_l[\![g]\!]_k^n\big)$ and ${}_l[\![g \,\mathbf{R}\, h]\!]_k^i = \bigwedge_{j=\min(i,l)}^{k} {}_l[\![h]\!]_k^j \vee \bigvee_{j=i}^{k} \big({}_l[\![g]\!]_k^j \wedge \bigwedge_{n=i}^{j} {}_l[\![h]\!]_k^n\big) \vee \bigvee_{j=l}^{i-1} \big({}_l[\![g]\!]_k^j \wedge \bigwedge_{n=i}^{k} {}_l[\![h]\!]_k^n \wedge \bigwedge_{n=l}^{j} {}_l[\![h]\!]_k^n\big)$.
- For the arbitrary LTL formula $f$, $[\![f]\!]_k^0 := [\![\mathrm{nnf}(f)]\!]_k^0$ and ${}_l[\![f]\!]_k^0 := {}_l[\![\mathrm{nnf}(f)]\!]_k^0$.

The propositional formula $[\![M, f]\!]_k$ is the conjunction of the initial-state predicate and $k$ copies of the transition relation with the disjunction of the no-back-loop condition together with the bounded translation of $f$ and, for each $l \le k$, the loop condition for $(k, l)$ together with the translation of $f$ for that loop. As a formula, $[\![M, f]\!]_k := [\![M]\!]_k \wedge \big( (\neg L_k \wedge [\![f]\!]_k^0) \vee \bigvee_{l=0}^{k} ({}_l L_k \wedge {}_l[\![f]\!]_k^0) \big)$.

**Theorem.** Let $M$ be a finite Kripke structure with initial states, in which every state has a successor and states are encoded by Boolean vectors, and let $f$ be an LTL formula. For every $k$, the propositional formula $[\![M, f]\!]_k$ is satisfiable if and only if $M \models_k \mathbf{E} f$.

## Depends on

- [Satisfaction of LTL formulas on ω-words](../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Satisfiability of a CNF formula](../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md)
- [Kripke structures with initial states](../../../Logic/temporal-logic/temporal-specification/kripke-structures-with-initial-states.md)
- [Bounded semantics captures existential LTL](bounded-semantics-captures-existential-ltl.md)

## Proof depends on

- [Satisfaction of LTL formulas on ω-words](../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Kripke structures with initial states](../../../Logic/temporal-logic/temporal-specification/kripke-structures-with-initial-states.md)
- [Bounded semantics captures existential LTL](bounded-semantics-captures-existential-ltl.md)

## Sources

- A. Biere, A. Cimatti, E. Clarke and Y. Zhu, "Symbolic model checking without BDDs", *TACAS 1999*, LNCS 1579, Springer, 1999, Theorem 16, <https://fmv.jku.at/papers/BiereCimattiClarkeZhu-TACAS99.pdf>
