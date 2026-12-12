# Milner's theorem: faithful encoding of lazy and call-by-value λ-calculi in the π-calculus

Functions and higher-order evaluation in the untyped $\lambda$-calculus can be encoded directly into pure first-order name-passing concurrency in the $\pi$-calculus while faithfully reflecting both lazy (call-by-name) and call-by-value operational semantics.

**Theorem (Milner, 1992).** Let $\Lambda$ be the untyped $\lambda$-calculus under lazy (call-by-name) evaluation $\to_{\mathrm{lazy}}$ and under Plotkin's call-by-value evaluation $\to_{\mathrm{cbv}}$, and let $\mathcal{P}_{\pi}$ be the polyadic/monadic $\pi$-calculus equipped with weak barbed / strong-up-to-$\tau$ bisimilarity $\approx$. There exist compositional, syntax-directed translations $⟦\cdot⟧^{\mathrm{lazy}}_p$ and $⟦\cdot⟧^{\mathrm{cbv}}_p$ mapping every $\lambda$-term $M$ and location channel $p$ to a $\pi$-calculus process such that:

1. (**Operational correspondence and reduction soundness**) Every lazy reduction $M \to_{\mathrm{lazy}} N$ is simulated by internal $\tau$-transitions $⟦M⟧^{\mathrm{lazy}}_p \Rightarrow \approx ⟦N⟧^{\mathrm{lazy}}_p$, and conversely every sequence of $\tau$-transitions of $⟦M⟧^{\mathrm{lazy}}_p$ corresponds to a lazy reduction sequence of $M$; moreover, the lazy encoding validates $\beta$-conversion up to weak bisimilarity ($⟦(\lambda x. M) N⟧^{\mathrm{lazy}}_p \approx ⟦M[N/x]⟧^{\mathrm{lazy}}_p$), while the call-by-value encoding validates call-by-value $\beta_v$-conversion ($⟦(\lambda x. M) V⟧^{\mathrm{cbv}}_p \approx ⟦M[V/x]⟧^{\mathrm{cbv}}_p$ for every value $V$).
2. (**Behavioral soundness**) Both encodings are sound for contextual / applicative equivalence: whenever $⟦M⟧^{\mathrm{lazy}}_p \approx ⟦N⟧^{\mathrm{lazy}}_p$ (respectively $⟦M⟧^{\mathrm{cbv}}_p \approx ⟦N⟧^{\mathrm{cbv}}_p$), $M$ and $N$ are observationally equivalent in the lazy (respectively call-by-value) $\lambda$-calculus (with the induced equivalence strictly coarser than $\beta$-equivalence, respectively $\beta_v$-equivalence, and equating only terms with identical convergence behavior under all applicative contexts).

## Depends on

- [Late transition semantics of the π-calculus](late-transition-semantics-of-the-pi-calculus.md)
- [Strong bisimulations up to restriction are contained in strong late bisimilarity](strong-bisimulations-up-to-restriction.md)
- [β-reduction](../../type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

- [Late transition semantics of the π-calculus](late-transition-semantics-of-the-pi-calculus.md)
- [Strong bisimulations up to restriction are contained in strong late bisimilarity](strong-bisimulations-up-to-restriction.md)
- [β-reduction](../../type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Expansion

Formalize the $\pi$-calculus with replication $!P$, weak bisimilarity $\approx$, and Milner's channel-parameterized call-by-name and call-by-value encodings ($⟦ \lambda x.\, M ⟧_p = p(x, q).⟦ M ⟧_q$, $⟦ M N ⟧_p = (\nu v)(⟦ M ⟧_v \mid \bar{v}\langle x, p \rangle \mid !x(r).⟦ N ⟧_r)$ for lazy $\lambda$-calculus, and the analogous value-passing encoding for CBV). Prove Milner's Replication Theorems (structural congruences and distributivity of private replicated resources over parallel composition), establish the Substitution Lemma $⟦ M[N/x] ⟧_p \approx (\nu x)(⟦ M ⟧_p \mid !x(r).⟦ N ⟧_r)$, and prove forward/backward operational correspondence and soundness for $\beta$-reduction.

## Sources

- R. Milner, "Functions as processes", *Mathematical Structures in Computer Science* 2(2) (1992), 119–141 (conference version: *ICALP 1990*, LNCS 443, 167–180).
