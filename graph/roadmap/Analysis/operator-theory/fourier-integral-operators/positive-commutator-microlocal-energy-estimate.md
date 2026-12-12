# Positive-commutator microlocal Sobolev propagation estimate

For a properly supported operator $P \in \Psi^m_{\mathrm{cl}}(X)$ with real principal symbol $p$, constructing a microlocal escape weight $e$ with $H_p(e^2) \ge 0$ along a null bicharacteristic segment and applying the sharp Gårding inequality to $\operatorname{Im}\langle Pu, E^* E u \rangle$ propagates $H^s$ regularity along the segment.

**Lemma (Hörmander positive-commutator estimate).** Let $P \in \Psi^m_{\mathrm{cl}}(X)$ be properly supported with real homogeneous principal symbol $p = \sigma_m(P)$, and let $\gamma \colon [0, T] \to \operatorname{Char}(P)$ ($T > 0$) be a compact null bicharacteristic segment. Let $u \in \mathcal{D}'(X)$ and $s \in \mathbb{R}$. Assume:

1. $Pu \in H^{s - m + 1}$ microlocally at every point of $\gamma([0, T])$ (meaning there exists $B \in \Psi^0_{\mathrm{cl}}(X)$ elliptic on $\gamma([0, T])$ with $BPu \in H^{s - m + 1}_{\mathrm{loc}}(X)$); and
2. $u \in H^s$ microlocally at $\gamma(0)$ (or, for backward propagation, at $\gamma(T)$).

Then there exist $A_1, A_2, G \in \Psi^0_{\mathrm{cl}}(X)$ with $A_1$ elliptic at $\gamma(T)$, $A_2$ elliptic at $\gamma(0)$, and $\operatorname{WF}'(G)$ supported in an arbitrarily small conic neighborhood of $\gamma([0, T])$ such that $u \in H^s$ microlocally at $\gamma(T)$ and, for every $N \in \mathbb{R}$,

$$
\|A_1 u\|_{H^s} \le C \left( \|A_2 u\|_{H^s} + \|G P u\|_{H^{s - m + 1}} + \|u\|_{H^{-N}} \right)
$$

whenever the right-hand side is finite (with $u$ localized to a fixed compact set).

## Depends on

- [Real principal type operators and null bicharacteristics](real-principal-type-and-null-bicharacteristics.md)
- [Sharp Gårding inequality](../pseudodifferential-calculus/sharp-garding-inequality.md)
- [Composition symbol expansion and Poisson bracket commutator](../pseudodifferential-calculus/composition-symbol-expansion.md)

## Proof depends on

- [Real principal type operators and null bicharacteristics](real-principal-type-and-null-bicharacteristics.md)
- [Sharp Gårding inequality](../pseudodifferential-calculus/sharp-garding-inequality.md)
- [Composition symbol expansion and Poisson bracket commutator](../pseudodifferential-calculus/composition-symbol-expansion.md)
- [Formal-adjoint symbol expansion for pseudodifferential operators](../pseudodifferential-calculus/formal-adjoint-symbol-expansion.md)
- [Microlocal elliptic regularity](../elliptic-pseudodifferential-operators/microlocal-elliptic-regularity.md)

## Sources

- Semyon Dyatlov and Maciej Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in Mathematics 200, American Mathematical Society, 2019, Appendix E (Section E.4, Theorem E.47), [DOI: 10.1090/gsm/200](https://doi.org/10.1090/gsm/200).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 12, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
