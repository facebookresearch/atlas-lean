# Uniqueness of active temporal context under HED temporal-scope rules

Under HED's temporal-scope validity rules (including implicit closing of an open scope by a repeated Onset of the same anchor and unanchored Duration/Delay intervals), the active context map is uniquely determined, piecewise constant, and computable in $O(N \log N)$ time.

**Theorem.** Let $\mathcal{E} = \{(t_k, d_k, e_k)\}_{k=1}^N$ be a time-stamped experimental event stream over $(\mathcal{S}, \mathcal{D}, T_{\max})$. Suppose $\mathcal{E}$ satisfies the HED temporal-scope validity rules (HED Specification v3.3.0, Sections 5.3.1–5.3.4):

1. for each anchor identifier $D$ (definition name plus placeholder value, if any), at most one `Onset`, `Offset`, or `Inset` marker anchored by $D$ occurs at any single timestamp $t$;

2. every `Offset` and every `Inset` anchored by $D$ at time $t_b$ is preceded by an earlier `Onset` of $D$ at some $t_a < t_b$ with no intervening `Offset` of $D$ (while a second `Onset` of $D$ at $t_2 > t_1$ while $D$ is open implicitly closes the interval $[t_1, t_2)$ and immediately opens a new scope at $t_2$, and any unclosed `Onset` closes at $T_{\max}$).

Then:

1. For every anchor $D$, the active scopes of $D$ form a uniquely determined finite sequence of pairwise-disjoint half-open intervals $[a_{D,1}, b_{D,1}), \dots, [a_{D,m_D}, b_{D,m_D}) \subseteq [0, T_{\max})$ with $b_{D,r} \le a_{D,r+1}$ (with equality $b_{D,r} = a_{D,r+1}$ precisely at an implicit re-`Onset` close), and each unanchored `(Duration/delta[, Delay/d], (tags))` group generates the unique half-open interval $[t_k + d,\, t_k + d + \delta) \cap [0, T_{\max})$.

2. The active context map $t \mapsto \operatorname{Ctx}_{\mathcal{E}}(t)$ is uniquely defined and piecewise constant (right-continuous with left limits) on $[0, T_{\max})$, and all event contexts $\operatorname{Ctx}_{\mathcal{E}}(t_k)$ ($k = 1, \dots, N$) are computable in $O((N + M_{\mathrm{sc}}) \log(N + M_{\mathrm{sc}}))$ time, where $M_{\mathrm{sc}}$ is the total number of temporal-scope markers.

**Proof sketch.** This is a direct finite-state sweep-line property derived from the rules of HED Specification v3.3.0 Section 5.3. Condition 1 strictly orders all timestamps $s_1 < s_2 < \dots < s_L$ of markers for a fixed anchor $D$. Running a deterministic 2-state automaton (`closed` / `open(start)`) across $s_1, \dots, s_L$ emits $[t_{\mathrm{start}}, s_r)$ on `Offset` (moving to `closed`) and emits $[t_{\mathrm{start}}, s_r)$ while transitioning to `open(s_r)` on a repeated `Onset`, finally emitting $[t_{\mathrm{start}}, T_{\max})$ if still `open` at the end. Condition 2 guarantees `Offset` and `Inset` never occur in state `closed`, so the emitted intervals for $D$ are unique, nonempty, and pairwise disjoint. Combining all anchored and unanchored intervals into a sorted endpoint sweep determines $\operatorname{Ctx}_{\mathcal{E}}(t_k)$ in $O((N + M_{\mathrm{sc}}) \log(N + M_{\mathrm{sc}}))$ time.

## Depends on

- [Time-stamped experimental event stream and active temporal context](timestamped-experimental-event-stream.md)

## Proof depends on

- [Time-stamped experimental event stream and active temporal context](timestamped-experimental-event-stream.md)

## Sources

- K. Robbins, D. Truong, S. Appelhoff, A. Delorme and S. Makeig, "Capturing the nature of events and event context using hierarchical event descriptors (HED)", *NeuroImage* 244 (2021), 118595, Section 2.5, [doi:10.1016/j.neuroimage.2021.118595](https://doi.org/10.1016/j.neuroimage.2021.118595).
- HED Working Group, *HED Specification v3.3.0* (fixed tag `v3.3.0`), Sections 5.3.1–5.3.4 and 5.5, [05_Advanced_annotation.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/05_Advanced_annotation.md).
