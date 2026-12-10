# Semiclassical wavefront set $\mathrm{WF}_h(u)$

For an $h$-tempered family of distributions $u = (u(h))_{0 < h \le h_0}$ on $\mathbb{R}^n$ (or a compact manifold $M$), the semiclassical wavefront set $\mathrm{WF}_h(u) \subseteq T^*M$ records the phase-space points $(x_0, \xi_0)$ where $u(h)$ fails to be $O(h^\infty)$ in $L^2$ after semiclassical microlocalization.

A family $u = (u(h))_{0 < h \le h_0}$ in $L^2(\mathbb{R}^n)$ (or $\mathcal{S}'(\mathbb{R}^n)$) is *$h$-tempered* if there exists $N \ge 0$ such that $\|u(h)\|_{H^{-N}_h} = O(h^{-N})$ as $h \to 0^+$ (for instance, any $L^2$-bounded family).

**Definition.** A point $(x_0, \xi_0) \in T^*\mathbb{R}^n$ does not lie in $\mathrm{WF}_h(u)$ if there exists $a \in C_c^\infty(T^*\mathbb{R}^n)$ with $a(x_0, \xi_0) \neq 0$ such that

$$
\|\operatorname{Op}_h^w(a) u(h)\|_{L^2(\mathbb{R}^n)} = O(h^\infty) \qquad \text{as } h \to 0^+
$$

(meaning bounded by $C_N h^N$ for every $N \ge 0$). The set $\mathrm{WF}_h(u)$ is closed in $T^*\mathbb{R}^n$ (not necessarily conic, as frequency scale is measured relative to $h^{-1}$), satisfies $\mathrm{WF}_h(Bu) \subseteq \mathrm{WF}_h(u)$ (and lies in $\operatorname{supp}(b)$) for $B = \operatorname{Op}_h^w(b)$ with $b \in S(1)$, and obeys semiclassical elliptic regularity: if $P(h) = \operatorname{Op}_h^w(p)$ with $p \in S(m)$ satisfies $|p(\rho_0; h)| \ge c > 0$ uniformly in $h \in (0, h_0]$, then $\rho_0 \notin \mathrm{WF}_h(P(h) u)$ implies $\rho_0 \notin \mathrm{WF}_h(u)$.

## Depends on

- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Hörmander's wavefront set](../../distributions/wavefront-sets/hormander-wavefront-set.md)

## Proof depends on

- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Semiclassical composition and Moyal commutator expansion](semiclassical-composition-and-moyal-commutator.md)
- [Semiclassical Calderón–Vaillancourt and sharp Gårding inequalities](semiclassical-calderon-vaillancourt-and-garding.md)

## Sources

- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Section 8.4 (Definition 8.4 and Theorem 8.13), [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
