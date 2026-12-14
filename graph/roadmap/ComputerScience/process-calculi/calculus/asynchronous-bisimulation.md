# Amadio–Castellani–Sangiorgi: asynchronous bisimulation

When outputs have no continuation an observer cannot see when a message is consumed, so the right labelled equivalence lets an input be matched by internal moves provided the message is put back.

**Theorem (Amadio, Castellani and Sangiorgi, 1998).** Work in the asynchronous π-calculus of the source, in which an output $\overline{a}b$ is a particle with no continuation, with its early labelled transition semantics. The labels are $\tau$, free outputs $\overline{a}b$, bound outputs $\overline{a}(b)$ (extrusion of a restricted name $b$), and early inputs $ab$ (reception of the name $b$ on $a$). Write $\Rightarrow$ for a possibly empty sequence of $\tau$-steps, $\xRightarrow{\alpha}$ for $\Rightarrow \xrightarrow{\alpha} \Rightarrow$, and $\xRightarrow{\hat\alpha}$ for $\Rightarrow$ if $\alpha = \tau$ and for $\xRightarrow{\alpha}$ otherwise. A *weak asynchronous bisimulation* is a symmetric relation $R$ on processes such that whenever $P \mathrel{R} Q$:

- if $P \xrightarrow{\alpha} P'$ with $\alpha$ equal to $\tau$, a free output or a bound output $\overline{a}(b)$ with $b$ not free in $P$ or $Q$, then $Q \xRightarrow{\hat\alpha} Q'$ with $P' \mathrel{R} Q'$;
- if $P \xrightarrow{ab} P'$, then either $Q \xRightarrow{ab} Q'$ with $P' \mathrel{R} Q'$, or $Q \Rightarrow Q'$ with $P' \mathrel{R} (Q' \mid \overline{a}b)$.

Weak asynchronous bisimilarity $\approx_a$ is the union of all such relations. For barbs, $P \downarrow_{\overline{a}}$ holds when $P$ can perform an output on the free name $a$, and $P \Downarrow_{\overline{a}}$ when $P \Rightarrow P' \downarrow_{\overline{a}}$; only output barbs are observed. Weak barbed bisimilarity $\dot\approx$ is the largest symmetric relation $R$ such that $P \mathrel{R} Q$ implies that $P \downarrow_{\overline{a}}$ gives $Q \Downarrow_{\overline{a}}$, and that $P \xrightarrow{\tau} P'$ gives $Q \Rightarrow Q'$ with $P' \mathrel{R} Q'$. Weak asynchronous barbed equivalence relates $P$ and $Q$ when $P \mid S \mathrel{\dot\approx} Q \mid S$ for every process $S$. Then $\approx_a$ is preserved by parallel composition and restriction, and on image-finite processes $\approx_a$ coincides with weak asynchronous barbed equivalence.

## Expansion

Soundness, $\approx_a \subseteq$ barbed equivalence, shows that $\approx_a$ implies weak barbed bisimilarity and is preserved by parallel composition; the parallel case uses the re-emission clause, because an input of $P$ consumed in a communication with an output of the context may be answered by $Q$ leaving the message in the context. Both clauses are weak, on silent steps as well as on visible ones: a leading inert $\tau$ is invisible to the $\tau$-closed barbs, so a strong first clause would give a relation strictly finer than weak barbed equivalence. The strong variant, with single steps throughout, is a different relation and is not stated here.

Completeness uses tester contexts. Output actions of $P$ are detected by parallel inputs that signal on fresh names; an input $ab$ cannot be observed directly, only through its effect, which is why the re-emission alternative appears. Image-finiteness lets an infinite family of testers be reduced to a single distinguishing context by the usual stratification argument.

Key unstated prerequisites needed before this node is ready for formalization:

- The asynchronous π-calculus with early labelled semantics, bound-output freshness conditions and the harmony between reductions and $\tau$-steps.
- Output barbs, weak barbed bisimilarity and its closure under parallel contexts.
- Preservation of $\approx_a$ by parallel composition and restriction, using the re-emission clause.
- Tester contexts for output and input actions, and the image-finiteness stratification argument.

## Depends on

- [Harmony lemma for the pi-calculus](../process-algebra-laws/harmony-lemma-for-the-pi-calculus.md)
- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)

## Proof depends on

- [Harmony lemma for the pi-calculus](../process-algebra-laws/harmony-lemma-for-the-pi-calculus.md)
- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)
- [Milner–Sangiorgi: barbed bisimulation and congruence](barbed-congruence-characterizes-bisimilarity.md)

## Sources

- R. M. Amadio, I. Castellani and D. Sangiorgi, "On bisimulations for the asynchronous π-calculus", Theoretical Computer Science 195(2) (1998), 291–324, [https://doi.org/10.1016/s0304-3975(97)00223-5](https://doi.org/10.1016/s0304-3975(97)00223-5) (the definition of weak asynchronous bisimulation with the re-emission input clause, its congruence properties, and its characterization as weak barbed equivalence on image-finite processes).
