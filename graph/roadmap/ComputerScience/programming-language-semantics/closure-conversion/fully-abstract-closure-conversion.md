# Ahmed–Blume: typed closure conversion is fully abstract

Typed closure conversion of a call-by-value polymorphic λ-calculus with existential and recursive types into the same language both preserves and reflects contextual equivalence, proved by showing that translation coincides with wrapping.

**Theorem (Ahmed and Blume, 2008).** Let $S$ be the call-by-value λ-calculus with types $\tau, \sigma ::= \alpha \mid \mathsf{int} \mid \forall[\bar\alpha](\bar\tau) \to \sigma \mid \exists \alpha.\tau \mid \tau_1 \times \dots \times \tau_n \mid \tau_1 + \tau_2 \mid \mu\alpha.\tau$. Here $\forall[\bar\alpha](\bar\tau) \to \sigma$ is the type of functions $\lambda[\bar\alpha](\bar x : \bar\tau).\, e$ abstracting over a list $\bar\alpha$ of type parameters and a list of value parameters, with $\tau_1 \to \tau_2 = \forall[\,](\tau_1) \to \tau_2$ (empty type-parameter list) and $\forall\alpha.\tau = \forall[\alpha]() \to \tau$. The target of closure conversion is the same language $S$, whose closed functions play the role of code.

- The type translation is $(\forall[\bar\alpha](\bar\tau) \to \sigma)^{+} = \exists \eta.\, (\forall[\bar\alpha](\bar\tau^{+}, \eta) \to \sigma^{+}) \times \eta$, and is homomorphic on the other constructors.
- The term translation $\Delta; \Gamma \vdash e : \tau \rightsquigarrow \hat e$ sends $\lambda[\bar\alpha](\bar x : \bar\tau).\, e$ with free variables $y_1, \dots, y_m$ to $\mathsf{pack}$ of the environment type $\Gamma(y_1)^{+} \times \dots \times \Gamma(y_m)^{+}$ together with the pair of closed code $\lambda[\bar\alpha](\bar x : \bar\tau^{+}, z).\, \hat e'$, which reads $y_1, \dots, y_m$ from the projections of $z$, and the environment tuple $(y_1, \dots, y_m)$.
- Application unpacks the closure and calls the code with the environment as an extra argument. The other constructs are translated homomorphically.

Contextual equivalence $\approx^{\mathrm{ctx}}$ quantifies over well-typed closing contexts of $S$ and observes termination. Then for all $\Delta; \Gamma \vdash e_1 : \tau \rightsquigarrow \hat e_1$ and $\Delta; \Gamma \vdash e_2 : \tau \rightsquigarrow \hat e_2$,

$$
\Delta; \Gamma^{+} \vdash \hat e_1 \approx^{\mathrm{ctx}} \hat e_2 : \tau^{+} \quad\Longleftrightarrow\quad \Delta; \Gamma \vdash e_1 \approx^{\mathrm{ctx}} e_2 : \tau .
$$

## Expansion

The proof does not back-translate target contexts. Instead it defines, for every type $\tau$, a pair of wrapper terms $W[\![\tau]\!]^{+}$ and $W[\![\tau]\!]^{-}$ converting between values of type $\tau$ and values of type $\tau^{+}$, and extends them to typing environments $\Gamma$ as contexts $W[\![\Gamma]\!]^{\pm}$. The key lemma, "translation and wrapping are equivalent", states for every derivation $\Delta; \Gamma \vdash e : \tau \rightsquigarrow \hat e$ that

$$
\Delta; \Gamma \vdash e \approx W[\![\Gamma]\!]^{+}[W[\![\tau]\!]^{-}(\hat e)] : \tau \qquad \text{and} \qquad \Delta; \Gamma^{+} \vdash \hat e \approx W[\![\Gamma]\!]^{-}[W[\![\tau]\!]^{+}(e)] : \tau^{+},
$$

where $\approx$ is a step-indexed logical relation that coincides with contextual equivalence. Theorem 8.1 then follows by moving contexts across this correspondence. For "$\Leftarrow$", an arbitrary target context $\hat C$ applied to $\hat e_i$ behaves as $C'[e_i]$ with the source context $C' = \hat C[W[\![\Gamma]\!]^{-}[W[\![\tau]\!]^{+}([\cdot])]]$. For "$\Rightarrow$", a source context $C$ applied to $e_i$ behaves as $\hat C'[\hat e_i]$ with $\hat C' = C[W[\![\Gamma]\!]^{+}[W[\![\tau]\!]^{-}([\cdot])]]$. Because source and target are the same language, these composite contexts are legitimate contexts on either side. The existential packaging hides the environment, and the parametric interpretation of type variables in the logical relation is what makes the wrappers behave correctly at hidden environment types.

Key unstated prerequisites needed before this node is ready for formalization:

- The language $S$, its typing, call-by-value operational semantics and contextual equivalence observing termination.
- The type and term translation of typed closure conversion and its type preservation.
- The step-indexed logical relation for $S$, its soundness and completeness for contextual equivalence, and the properties of the wrappers (the paper's §6.2), leading to Lemma 7.1.

## Depends on

- [Contextual equivalence](../pcf-and-computational-adequacy/operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-equiv.md)

## Proof depends on

- [Contextual equivalence](../pcf-and-computational-adequacy/operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-equiv.md)

## Sources

- A. Ahmed and M. Blume, "Typed closure conversion preserves observational equivalence", *Proceedings of the 13th ACM SIGPLAN International Conference on Functional Programming (ICFP 2008)*, 157–168, [https://doi.org/10.1145/1411204.1411227](https://doi.org/10.1145/1411204.1411227). The locators are: §3 and Figure 2 (syntax), §5 and Figure 6 (closure conversion, rules ∀→-I and ∀→-E), §6 and Figure 7 (wrappers), Lemma 7.1 (translation and wrapping are equivalent) and Theorem 8.1 (fully abstract closure conversion).
