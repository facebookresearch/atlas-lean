# Milner's theorem: encoding lazy and call-by-value λ-calculi in the π-calculus

Higher-order function application and evaluation in the untyped $\lambda$-calculus can be encoded into first-order name-passing processes in the $\pi$-calculus, simulating both lazy (call-by-name) and call-by-value evaluation up to weak bisimilarity.

**Theorem (Milner, 1992).** Let $\Lambda$ be the untyped $\lambda$-calculus equipped with Abramsky's lazy (weak head) reduction $\to_{\mathrm{lazy}}$ and Plotkin's call-by-value reduction $\to_{\mathrm{cbv}}$, and let $\pi$ be Milner's monadic $\pi$-calculus (using polyadic communication as standard syntactic sugar) equipped with weak bisimilarity $\approx$. There exist compositional, syntax-directed translations $⟦\cdot⟧^{\mathrm{lazy}}_p$ and $⟦\cdot⟧^{\mathrm{cbv}}_p$ mapping every $\lambda$-term $M$ and location channel $p$ to a $\pi$-calculus process such that:

1. (**Lazy encoding: operational correspondence and $\beta$-soundness**) For every $\lambda$-term $M$ and location channel $p$:
    - if $M \to_{\mathrm{lazy}} N$, then $⟦M⟧^{\mathrm{lazy}}_p \Rightarrow Q$ for a process $Q$ satisfying $Q \approx ⟦N⟧^{\mathrm{lazy}}_p$ (internal $\tau$-transitions up to weak bisimilarity);
    - $M$ converges under $\to_{\mathrm{lazy}}$ to an abstraction $\lambda x. M'$ if and only if $⟦M⟧^{\mathrm{lazy}}_p$ can perform internal $\tau$-transitions to a process able to interact on channel $p$ (yielding a process weakly bisimilar to $⟦\lambda x. M'⟧^{\mathrm{lazy}}_p$);
    - the lazy encoding validates $\beta$-conversion up to weak bisimilarity: $⟦(\lambda x. M) N⟧^{\mathrm{lazy}}_p \approx ⟦M[N/x]⟧^{\mathrm{lazy}}_p$.
2. (**Call-by-value encoding: operational correspondence and $\beta_v$-soundness**) Analogously, $⟦\cdot⟧^{\mathrm{cbv}}_p$ simulates Plotkin's call-by-value reduction $\to_{\mathrm{cbv}}$ (matching convergence to values up to weak bisimilarity) and validates call-by-value $\beta_v$-conversion up to weak bisimilarity: $⟦(\lambda x. M) V⟧^{\mathrm{cbv}}_p \approx ⟦M[V/x]⟧^{\mathrm{cbv}}_p$ for every value $V$.

## Depends on

- [Processes of the π-calculus](the-calculus-syntax-substitution-structural-cong/proc.md)
- [Reduction relation of the π-calculus](the-calculus-syntax-substitution-structural-cong/step.md)
- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)
- [Late transition semantics of the π-calculus](../late-bisimulation-in-the-pi-calculus/late-transition-semantics-of-the-pi-calculus.md)
- [β-reduction](../../type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

None.

## Expansion

Formalize Milner's lazy encoding in the $\pi$-calculus: $⟦x⟧_p = \bar{x}\langle p \rangle$, $⟦\lambda x. M⟧_p = p(x, q).\, ⟦M⟧_q$, and $⟦M N⟧_p = (\nu q)\,(⟦M⟧_q \mid (\nu x)\,(\bar{q}\langle x, p \rangle \mid !x(r).\, ⟦N⟧_r))$ (using standard monadic desugaring for binary channel tuples), together with Milner's call-by-value encoding. Formalize Milner's replication theorems (laws for replicated servers $!x(r).\, P$ under weak bisimilarity $\approx$, including the substitution-as-server law $(\nu x)\,(⟦M⟧_p \mid !x(r).\, ⟦N⟧_r) \approx ⟦M[N/x]⟧_p$) to prove operational correspondence (accounting for microstep administrative $\tau$-transitions) and $\beta$ / $\beta_v$ soundness under $\approx$ (Milner, 1992, Sections 3–5). Full behavioral characterizations of the induced $\lambda$-theories (such as Lévy–Longo tree equivalence) belong on separate pages citing Sangiorgi.

## Sources

- R. Milner, "Functions as processes", *Mathematical Structures in Computer Science* 2(2) (1992), 119–141, Sections 3–5 (conference version: *ICALP 1990*, LNCS 443, 167–180).
