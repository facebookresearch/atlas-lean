# Semiclassical Calderón–Vaillancourt and sharp Gårding inequalities

In semiclassical Weyl quantization, bounded symbols $a \in S_\delta(1)$ ($0 \le \delta \le 1/2$) yield $h$-uniformly $L^2$-bounded operators whose norm asymptotically never exceeds $\sup |a|$, and nonnegative real symbols obey semiclassical sharp Gårding ($-Ch$) and Fefferman–Phong ($-Ch^2$) lower bounds.

**Theorem.** Let $n \ge 1$ and $h \in (0, 1]$.

1. **Semiclassical Calderón–Vaillancourt.** There exist $M = M(n) \ge 0$ and $C = C(n) > 0$ such that for all $a \in S_{1/2}(1)$,

$$
\|\operatorname{Op}_h^w(a)\|_{L^2(\mathbb{R}^n) \to L^2(\mathbb{R}^n)} \le C \sum_{|\alpha| \le M} h^{|\alpha|/2} \sup_{z \in \mathbb{R}^{2n}} |\partial_z^\alpha a(z; h)|.
$$

If moreover $a \in S(1)$ is independent of $h$ (or $a = a_0 + O(h)$ in $S(1)$), then

$$
\limsup_{h \to 0^+} \|\operatorname{Op}_h^w(a)\|_{L^2 \to L^2} \le \sup_{(x, \xi) \in \mathbb{R}^{2n}} |a_0(x, \xi)|.
$$

2. **Semiclassical sharp Gårding and Fefferman–Phong.** If $a \in S(1)$ is real-valued and $a(x, \xi; h) \ge 0$ for all $(x, \xi) \in \mathbb{R}^{2n}$, then there exists $C > 0$ independent of $h \in (0, h_0]$ such that the semiclassical sharp Gårding inequality holds,

$$
\langle \operatorname{Op}_h^w(a) u, u \rangle_{L^2} \ge -C h \|u\|_{L^2}^2,
$$

and, via the unitary rescaling $b(y, \eta) = a(h^{1/2} y, h^{1/2} \eta)$ reducing $\operatorname{Op}_h^w(a)$ to $\operatorname{Op}_1^w(b)$ with $\partial^4 b = O(h^2)$, the Fefferman–Phong inequality yields

$$
\langle \operatorname{Op}_h^w(a) u, u \rangle_{L^2(\mathbb{R}^n)} \ge -C h^2 \|u\|_{L^2(\mathbb{R}^n)}^2 \qquad \text{for all } u \in \mathcal{S}(\mathbb{R}^n).
$$

## Depends on

- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Calderón–Vaillancourt $L^2$-boundedness theorem](../pseudodifferential-calculus/calderon-vaillancourt-l2-boundedness.md)
- [Sharp Gårding inequality](../pseudodifferential-calculus/sharp-garding-inequality.md)

## Proof depends on

- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Semiclassical composition and Moyal commutator expansion](semiclassical-composition-and-moyal-commutator.md)
- [Calderón–Vaillancourt $L^2$-boundedness theorem](../pseudodifferential-calculus/calderon-vaillancourt-l2-boundedness.md)
- [Sharp Gårding inequality](../pseudodifferential-calculus/sharp-garding-inequality.md)
- [Fefferman–Phong inequality](../pseudodifferential-calculus/fefferman-phong-inequality.md)

## Sources

- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Theorems 4.23, 4.32, and 5.1, [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
- Charles Fefferman and Duong H. Phong, "On positivity of pseudo-differential operators", *Proc. Natl. Acad. Sci. USA* **75** (1978), 4673–4674, [DOI: 10.1073/pnas.75.10.4673](https://doi.org/10.1073/pnas.75.10.4673).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Theorem 18.6.8, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
