# Bounded semantics captures existential LTL

Bounded model checking searches for witnesses of an existential LTL property on paths of a finite Kripke structure cut off after $k$ steps. This page asks how the bounded semantics $\models_k$, which reads a formula on such a path prefix, relates to the ordinary semantics of $\mathbf{E} f$ on infinite paths.

Let $M = (S, I, T, L)$ be a finite Kripke structure with initial states. $S$ is a finite set of states, encoded by Boolean vectors, and $I \subseteq S$ is the set of initial states. $T \subseteq S \times S$ is the transition relation, in which every state has a successor, and $L$ labels each state with the atomic propositions true in it. We write $s \to s'$ for $(s, s') \in T$. A path is an infinite sequence $\pi = (s_0, s_1, \dots)$ of states with $s_i \to s_{i+1}$ for all $i$.

**LTL and its semantics.** LTL formulas are built from atomic propositions $p$ with $\neg$, $\wedge$, $\vee$ and the temporal operators $\mathbf{X}$ (next), $\mathbf{F}$ (eventually), $\mathbf{G}$ (always), $\mathbf{U}$ (until) and $\mathbf{R}$ (release). For a path $\pi = (s_0, s_1, \dots)$ and $i \ge 0$:

- $\pi \models^i p$ if and only if $p \in L(s_i)$, and $\pi \models^i \neg g$ if and only if not $\pi \models^i g$;
- $\pi \models^i g \wedge h$ if and only if $\pi \models^i g$ and $\pi \models^i h$, and $\pi \models^i g \vee h$ if and only if $\pi \models^i g$ or $\pi \models^i h$;
- $\pi \models^i \mathbf{X} g$ if and only if $\pi \models^{i+1} g$;
- $\pi \models^i \mathbf{F} g$ if and only if $\pi \models^j g$ for some $j \ge i$, and $\pi \models^i \mathbf{G} g$ if and only if $\pi \models^j g$ for all $j \ge i$;
- $\pi \models^i g \,\mathbf{U}\, h$ if and only if, for some $j \ge i$, $\pi \models^j h$ holds and $\pi \models^n g$ holds for all $i \le n < j$;
- $\pi \models^i g \,\mathbf{R}\, h$ if and only if $\pi \models^j h$ for all $j \ge i$, or, for some $j \ge i$, $\pi \models^j g$ holds and $\pi \models^n h$ holds for all $i \le n \le j$.

$\pi \models f$ means $\pi \models^0 f$. $M \models \mathbf{E} f$ means that some path $\pi$ of $M$ with $s_0 \in I$ satisfies $f$.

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

**Theorem.** Let $M$ be a finite Kripke structure with initial states, in which every state has a successor and states are encoded by Boolean vectors, and let $f$ be an LTL formula. Then $M \models \mathbf{E} f$ (some path from an initial state satisfies $f$) if and only if $M \models_k \mathbf{E} f$ for some $k$.

## Depends on

- [Satisfaction of LTL formulas on ω-words](../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Kripke structures with initial states](../../../Logic/temporal-logic/temporal-specification/kripke-structures-with-initial-states.md)

## Proof depends on

- [Satisfaction of LTL formulas on ω-words](../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Kripke structures with initial states](../../../Logic/temporal-logic/temporal-specification/kripke-structures-with-initial-states.md)

## Sources

- A. Biere, A. Cimatti, E. Clarke and Y. Zhu, "Symbolic model checking without BDDs", *TACAS 1999*, LNCS 1579, Springer, 1999, Theorem 9, <https://fmv.jku.at/papers/BiereCimattiClarkeZhu-TACAS99.pdf>
