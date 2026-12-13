# Hyland–Ong and Abramsky–Jagadeesan–Malacaria theorem: fully abstract game semantics for PCF

Unlike the continuous Scott domain model of PCF (which fails full abstraction due to parallel-or; see `the-scott-model-of-pcf-is-not-fully-abstract.md`), the intrinsic observational quotient of Hyland–Ong arena game semantics yields an intensional, syntax-independent fully abstract model of sequential PCF.

**Theorem (Hyland and Ong, 2000).** Let $\mathcal{G}_{\mathrm{HO}}$ be the Cartesian closed category of Hyland–Ong arenas and innocent, well-bracketed strategies, and let $\mathcal{G}_{\mathrm{HO}} / {\approx}$ be its quotient by the intrinsic observational equivalence relation $\approx$ (identifying two strategies $\sigma, \tau : 1 \to A$ whenever they exhibit the same convergence behavior against all innocent, well-bracketed test strategies $A \to \Sigma$). Interpreting PCF types as arenas and PCF terms as equivalence classes of innocent, well-bracketed strategies in $\mathcal{G}_{\mathrm{HO}} / {\approx}$ yields a sound, adequate, and **fully abstract** denotational model of PCF:

1. (**Finite definability**) Every compact (finite) innocent, well-bracketed strategy on a PCF type arena is the denotation of a closed PCF term.
2. (**Full abstraction**) For all closed PCF terms $M, N : \tau$,

$$
M \simeq_{\mathrm{ctx}} N \quad \Longleftrightarrow \quad [⟦M⟧] = [⟦N⟧] \text{ in } \mathcal{G}_{\mathrm{HO}} / {\approx}.
$$

Independently, Abramsky, Jagadeesan, and Malacaria (2000) constructed a quotiented category of AJM games and history-free strategies providing the first syntax-independent description of the fully abstract model for PCF (proving compact definability for a simple extension of PCF and full abstraction for PCF itself).

## Depends on

- [PCF terms](tm.md)
- [Big-step call-by-name evaluation of PCF](eval.md)
- [Contextual equivalence in PCF](ctx-equiv.md)

## Proof depends on

None.

## Expansion

Add planned definition pages for Hyland–Ong arenas (moves partitioned into Player/Opponent and Question/Answer with an enabling relation), justified plays, P-views, innocent well-bracketed strategies, strategy composition via parallel interaction + hiding, and the intrinsic observational preorder $\lesssim$ and quotient $\mathcal{G}_{\mathrm{HO}} / {\approx}$. Prove: (1) $\mathcal{G}_{\mathrm{HO}}$ is a Cartesian closed category with a fixpoint operator; (2) soundness and computational adequacy of the PCF interpretation; (3) the Hyland–Ong Factorization / Finite Definability Theorem showing every finite innocent well-bracketed strategy is definable by a canonical PCF Böhm-tree / case-tree term; and (4) full abstraction of the intrinsic quotient $\mathcal{G}_{\mathrm{HO}} / {\approx}$ directly from soundness, adequacy, and finite definability.

## Background

- [The Scott model of PCF is not fully abstract](../domain-theoretic-models/the-scott-model-of-pcf-is-not-fully-abstract.md)

## Sources

- J. M. E. Hyland and C.-H. L. Ong, "On full abstraction for PCF: I, II, and III", *Information and Computation* 163(2) (2000), 285–408, Parts I–III.
- S. Abramsky, R. Jagadeesan, and P. Malacaria, "Full abstraction for PCF", *Information and Computation* 163(2) (2000), 409–470.
